import Lean
/-!
Dump the constant dependency graph of a compiled Lean environment, split by structure field.

For every constant defined in a module whose name starts with `OAI`, print the project constants its type
and value mention.  Arguments of a structure constructor are attributed to the field they fill, and each
place where a field is read (projection, `casesOn`/`rec` with a used binder) is recorded.  A later pass can
then compute which declarations survive when fields nobody reads are dropped.

usage: dump ROOT_MODULE OUT_FILE     (LEAN_PATH must contain every .olean)
-/
open Lean

structure SInfo where
  sid : Nat
  ind : Name
  ctor : Name
  nparams : Nat
  nfields : Nat
  deriving Inhabited

structure Ctx where
  ids : Std.HashMap Name Nat
  ctors : Std.HashMap Name SInfo
  elims : Std.HashMap Name (SInfo × Nat)   -- eliminator ↦ (structure, index of the minor premise)
  inds : Std.HashMap Name SInfo

structure BState where
  seen : Std.HashSet USize := {}
  refs : Std.HashSet Nat := {}
  uses : Std.HashSet Nat := {}
  /-- the expression mentions a metaprogramming constant (syntax, macros, elaborators, attributes) -/
  isMeta : Bool := false
  /-- `Name` literals in the expression: metaprograms refer to declarations this way -/
  lits : Std.HashSet Name := {}
  deriving Inhabited

abbrev FB := Std.HashMap Nat BState

@[inline] def fkey (s : SInfo) (i : Nat) : Nat := s.sid * 4096 + i

def isMetaName (n : Name) : Bool :=
  match n.components with
  | `Lean :: c :: _ => !(c == `Grind || c == `Omega || c == `Order || c == `RArray || c == `ofReduceBool
      || c == `reduceBool || c == `trustCompiler)
  | `Qq :: _ | `Aesop :: _ => true
  | `Mathlib :: `Meta :: _ | `Mathlib :: `Tactic :: _ => true
  | _ => false

def isNameCtor (n : Name) : Bool :=
  n == ``Lean.Name.mkStr || n == ``Lean.Name.str || n == ``Lean.Name.mkNum || n == ``Lean.Name.num
    || n == ``Lean.Name.mkSimple || n == ``Lean.Name.mkStr1 || n == ``Lean.Name.mkStr2 || n == ``Lean.Name.mkStr3
    || n == ``Lean.Name.mkStr4 || n == ``Lean.Name.mkStr5 || n == ``Lean.Name.mkStr6 || n == ``Lean.Name.mkStr7
    || n == ``Lean.Name.mkStr8

/-- The name a closed `Name` literal denotes. -/
partial def nameLit? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const fn _ =>
    let args := e.getAppArgs
    if fn == ``Lean.Name.anonymous then some .anonymous
    else if (fn == ``Lean.Name.mkStr || fn == ``Lean.Name.str) && args.size == 2 then
      match args[1]! with
      | .lit (.strVal s) => (nameLit? args[0]!).map (·.str s)
      | _ => none
    else if (fn == ``Lean.Name.mkNum || fn == ``Lean.Name.num) && args.size == 2 then
      match args[1]! with
      | .lit (.natVal k) => (nameLit? args[0]!).map (·.num k)
      | _ => none
    else if isNameCtor fn then
      args.foldl (init := some Name.anonymous) fun acc a =>
        match acc, a with
        | some p, .lit (.strVal s) => some (p.str s)
        | _, _ => none
    else none
  | _ => none

def peelLam : Nat → Expr → Array Expr → Array Expr × Expr
  | n+1, .lam _ t b _, acc => peelLam n b (acc.push t)
  | _, e, acc => (acc, e)

mutual
unsafe def go (c : Ctx) (inField : Bool) (e : Expr) (b : BState) (fb : FB) : BState × FB :=
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ => (b, fb)
  | .const n _ =>
    match c.ids[n]? with
    | some i => ({ b with refs := b.refs.insert i }, fb)
    | none => if !b.isMeta && isMetaName n then ({ b with isMeta := true }, fb) else (b, fb)
  | _ =>
    let p := ptrAddrUnsafe e
    if b.seen.contains p then (b, fb) else
    let b := { b with seen := b.seen.insert p }
    match e with
    | .app .. => goApp c inField e b fb
    | .lam _ t body _ | .forallE _ t body _ =>
      let (b, fb) := go c inField t b fb
      go c inField body b fb
    | .letE _ t v body _ =>
      let (b, fb) := go c inField t b fb
      let (b, fb) := go c inField v b fb
      go c inField body b fb
    | .mdata _ x => go c inField x b fb
    | .proj tn i x =>
      let b := match c.inds[tn]? with
        | some s => { b with uses := b.uses.insert (fkey s i) }
        | none => b
      go c inField x b fb
    | _ => (b, fb)

unsafe def goArgs (c : Ctx) (inField : Bool) (args : Array Expr) (b : BState) (fb : FB) : BState × FB :=
  args.foldl (init := (b, fb)) fun (b, fb) a => go c inField a b fb

unsafe def goApp (c : Ctx) (inField : Bool) (e : Expr) (b : BState) (fb : FB) : BState × FB :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  let (b, fb) := go c inField fn b fb
  match fn with
  | .const n _ =>
    if isNameCtor n then
      match nameLit? e with
      | some nm => ({ b with lits := b.lits.insert nm }, fb)
      | none => goArgs c inField args b fb
    else
    match c.ctors[n]? with
    | some s =>
      if !inField && args.size ≥ s.nparams + s.nfields then Id.run do
        let mut b := b
        let mut fb := fb
        for i in [0:args.size] do
          let a := args[i]!
          if i < s.nparams || i ≥ s.nparams + s.nfields then
            let r := go c false a b fb
            b := r.1; fb := r.2
          else
            let k := fkey s (i - s.nparams)
            let st := fb.getD k {}
            let r := go c true a st (fb.erase k)
            fb := r.2.insert k r.1
        return (b, fb)
      else goArgs c inField args b fb
    | none =>
      match c.elims[n]? with
      | some (s, mi) =>
        if h : mi < args.size then
          let (tys, body) := peelLam s.nfields args[mi] #[]
          if tys.size == s.nfields then Id.run do
            let mut b := b
            let mut fb := fb
            -- which fields does the body read?
            for i in [0:s.nfields] do
              if body.hasLooseBVar (s.nfields - 1 - i) then
                b := { b with uses := b.uses.insert (fkey s i) }
            -- binder types belong to the field they describe
            for j in [0:s.nfields] do
              let t := tys[j]!
              if inField then
                let r := go c true t b fb
                b := r.1; fb := r.2
              else
                let k := fkey s j
                let mut st := fb.getD k {}
                for i in [0:j] do
                  if t.hasLooseBVar (j - 1 - i) then st := { st with uses := st.uses.insert (fkey s i) }
                let r := go c true t st (fb.erase k)
                fb := r.2.insert k r.1
            let r := go c inField body b fb
            b := r.1; fb := r.2
            for i in [0:args.size] do
              if i != mi then
                let r := go c inField args[i]! b fb
                b := r.1; fb := r.2
            return (b, fb)
          else
            -- not a literal lambda: assume every field is read
            let b := (List.range s.nfields).foldl (init := b) fun b i => { b with uses := b.uses.insert (fkey s i) }
            goArgs c inField args b fb
        else
          let b := (List.range s.nfields).foldl (init := b) fun b i => { b with uses := b.uses.insert (fkey s i) }
          goArgs c inField args b fb
      | none => goArgs c inField args b fb
  | _ => goArgs c inField args b fb
end

def fmt (xs : Std.HashSet Nat) : String :=
  xs.fold (init := "") fun acc x => acc ++ " " ++ toString x

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opq" | .axiomInfo _ => "ax"
  | .quotInfo _ => "quot" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

unsafe def run (root : Name) (out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := false)
  let mods := env.allImportedModuleNames
  let isOAI := mods.map fun m => m.getRoot == `OAI
  -- project constants
  let names : Array (Name × ConstantInfo × Nat) := env.constants.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some idx => if isOAI[idx.toNat]! then acc.push (n, ci, idx.toNat) else acc
    | none => acc
  let ids : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i].1 i
    return m
  -- structure-like inductives of the project
  let mut ctors : Std.HashMap Name SInfo := {}
  let mut elims : Std.HashMap Name (SInfo × Nat) := {}
  let mut inds : Std.HashMap Name SInfo := {}
  let mut sinfos : Array SInfo := #[]
  for (n, ci, _) in names do
    if let .inductInfo iv := ci then
      if iv.numIndices == 0 && !iv.isRec then
        if let [ctor] := iv.ctors then
          if let some (.ctorInfo cv) := env.find? ctor then
            if cv.numFields > 0 && cv.numFields < 4096 then
              let s : SInfo := { sid := sinfos.size, ind := n, ctor, nparams := iv.numParams, nfields := cv.numFields }
              sinfos := sinfos.push s
              ctors := ctors.insert ctor s
              inds := inds.insert n s
              elims := elims.insert (n ++ `rec) (s, iv.numParams + 1)
              elims := elims.insert (n ++ `casesOn) (s, iv.numParams + 2)
              elims := elims.insert (n ++ `recOn) (s, iv.numParams + 2)
  let c : Ctx := { ids, ctors, elims, inds }
  let h ← IO.FS.Handle.mk out .write
  for i in [0:mods.size] do
    if isOAI[i]! then h.putStrLn s!"M {i} {mods[i]!}"
  for s in sinfos do
    let fields : Array Name := match env.find? s.ctor with
      | some ci => Id.run do
        let mut t := ci.type
        let mut acc := #[]
        for i in [0:s.nparams + s.nfields] do
          match t with
          | .forallE nm _ b _ =>
            if i ≥ s.nparams then acc := acc.push nm
            t := b
          | _ => pure ()
        return acc
      | none => #[]
    h.putStrLn s!"S {s.sid} {ids[s.ind]!} {ids.getD s.ctor 0} {s.nparams} {s.nfields} {" ".intercalate (fields.toList.map toString)}"
  let mut count := 0
  for (n, ci, midx) in names do
    let id := ids[n]!
    let (l0, l1) := match declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    h.putStrLn s!"C {id} {kindOf ci} {midx} {l0} {l1} {n}"
    let aux := isAuxRecursor env n || (match ci with | .recInfo _ => true | _ => false)
    if aux then
      match ids[n.getPrefix]? with
      | some p => h.putStrLn s!"t {p} |"
      | none => pure ()
    else
      -- type
      let mut tb : BState := {}
      let mut fb : FB := {}
      match ci, ctors[n]? with
      | .ctorInfo _, some s =>
        let mut t := ci.type
        for i in [0:s.nparams + s.nfields] do
          match t with
          | .forallE _ d b _ =>
            if i < s.nparams then
              tb := (go c true d tb {}).1
            else
              let j := i - s.nparams
              let k := fkey s j
              let mut st := fb.getD k {}
              for i' in [0:j] do
                if d.hasLooseBVar (j - 1 - i') then st := { st with uses := st.uses.insert (fkey s i') }
              fb := fb.insert k (go c true d st {}).1
            t := b
          | _ => pure ()
        tb := (go c true t tb {}).1
      | _, _ => tb := (go c true ci.type tb {}).1
      if let .inductInfo iv := ci then
        for ct in iv.ctors do
          if let some j := ids[ct]? then tb := { tb with refs := tb.refs.insert j }
      if let .ctorInfo cv := ci then
        if let some j := ids[cv.induct]? then tb := { tb with refs := tb.refs.insert j }
      h.putStrLn s!"t{fmt tb.refs} |{fmt tb.uses}"
      let mut isMeta := tb.isMeta
      let mut lits := tb.lits
      -- value
      let val? : Option Expr := match ci with
        | .thmInfo v => some v.value | .defnInfo v => some v.value | .opaqueInfo v => some v.value | _ => none
      if let some v := val? then
        let (vb, fb') := go c false v {} fb
        fb := fb'
        h.putStrLn s!"v{fmt vb.refs} |{fmt vb.uses}"
        isMeta := isMeta || vb.isMeta
        lits := vb.lits.fold (init := lits) fun acc x => acc.insert x
      for (k, st) in fb.toList do
        h.putStrLn s!"f {k}{fmt st.refs} |{fmt st.uses}"
        isMeta := isMeta || st.isMeta
        lits := st.lits.fold (init := lits) fun acc x => acc.insert x
      -- metaprogramming code is kept as a root; the names it quotes are printed for the reader to resolve
      if isMeta then h.putStrLn "x"
      for nm in lits do
        if !nm.isAnonymous then h.putStrLn s!"n {nm}"
    count := count + 1
    if count % 100000 == 0 then IO.eprintln s!"{count} / {names.size}"
  h.flush
  IO.eprintln s!"done: {names.size} constants, {sinfos.size} structures, {mods.size} modules"

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [root, out] => run root.toName out; return 0
  | _ => IO.eprintln "usage: dump ROOT_MODULE OUT_FILE"; return 1

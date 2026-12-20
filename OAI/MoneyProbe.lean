import OAI.NumberTheory.BSD.RADCOM.C04.Search.Alignment
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Assign
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Beacon
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Book
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Budget
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Density
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Face
import OAI.NumberTheory.BSD.RADCOM.C04.Search.LeafLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Load
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Packet
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Plan
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Return
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Ruler
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Stage
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tune
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.AdvanceProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.BinProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Deck
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Drive
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Edge
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Gaussian
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.NavigateProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.OrdersProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsLarge
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Regression
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Road
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Send
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Shape
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Starting
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scales
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Batch
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Cluster
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Probe
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Balance
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.OneTag
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Letters
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Motion
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Redeem
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Torch
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Rounding
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.BoardExist
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Return
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Row
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Site
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Prices
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Scales
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Expand
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Mixer
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Potential
import OAI.NumberTheory.ShaFiniteness.Base
import OAI.NumberTheory.ShaFiniteness.Edge.Round
import OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Budget
import OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Select
import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Limit
import OAI.NumberTheory.ShaFiniteness.Thermal.Core
import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Cohere
import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer
import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Collision
import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Window

/-! Temporary measurement of what `money` uses at its call sites (not for merging). -/

open Lean Elab Command

run_cmd liftCoreM <| show CoreM Unit from do
  let env ← getEnv
  let markName := `OAI.NumberTheory.HeckeWeil.Money.mark
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut cone : Std.HashSet Name := {}
  cone := cone.insert `OAI.NumberTheory.HeckeWeil.Money
  let mut sites : Array (String × String) := #[]
  for i in [:names.size] do
    let md := data[i]!
    unless md.imports.any (fun imp => cone.contains imp.module) do continue
    cone := cone.insert names[i]!
    let modStr := match names[i]! with
      | .str (.str _ a) b => a ++ "." ++ b
      | n => n.toString
    for ci in md.constants do
      let some v := ci.value? (allowOpaque := true) | continue
      let mut stack : Array Expr := #[v]
      let mut seen : Std.HashSet Expr := {}
      while !stack.isEmpty do
        let e := stack.back!
        stack := stack.pop
        if seen.contains e then continue
        seen := seen.insert e
        match e with
        | .app f a =>
          if e.isAppOfArity markName 3 then
            if let .lit (.strVal s) := e.appFn!.appFn!.appArg! then
              sites := sites.push (modStr, s)
          stack := (stack.push f).push a
        | .lam _ d b _ => stack := (stack.push d).push b
        | .forallE _ d b _ => stack := (stack.push d).push b
        | .letE _ t x b _ => stack := ((stack.push t).push x).push b
        | .mdata _ b => stack := stack.push b
        | .proj _ _ b => stack := stack.push b
        | _ => pure ()
  let mut winners : Std.HashMap String Nat := {}
  let mut scopeWins : Std.HashMap String Nat := {}
  let mut portfolios : Std.HashMap String Nat := {}
  let mut boostSites : Array String := #[]
  let mut strongSites : Array String := #[]
  let mut tagSites : Std.HashMap String (Array String) := {}
  for (m, s) in sites do
    let ps := s.splitOn "|"
    if ps.length < 4 then continue
    let loc := m ++ ":" ++ ps[0]!
    let w := ps[1]!
    let pf := ps[2]!
    winners := winners.insert w (winners.getD w 0 + 1)
    portfolios := portfolios.insert pf (portfolios.getD pf 0 + 1)
    let wparts := w.splitOn "/"
    let cname := wparts[0]!
    let k := wparts.getLast!
    let words := cname.splitOn " "
    let scope := words[0]!
    scopeWins := scopeWins.insert scope (scopeWins.getD scope 0 + 1)
    if words.any (fun x => x == "expand" || x == "field" || x == "overlap") then
      boostSites := boostSites.push (loc ++ "=" ++ cname)
    if k != "0" && k != "1" then strongSites := strongSites.push (loc ++ "=" ++ w)
    for t in ps[3]!.splitOn "," do
      if t.isEmpty then continue
      tagSites := tagSites.insert t ((tagSites.getD t #[]).push loc)
  let fmtMap (m : Std.HashMap String Nat) : String :=
    " ".intercalate ((m.toArray.qsort (fun a b => a.2 > b.2)).toList.map fun (k, n) => s!"[{k}]={n}")
  let tagLine := " ".intercalate ((tagSites.toArray.qsort (fun a b => a.2.size > b.2.size)).toList.map
    fun (k, v) => s!"{k}={v.size}")
  let rare := " ".intercalate ((tagSites.toArray.filter (·.2.size ≤ 3)).toList.map
    fun (k, v) => s!"{k}@{",".intercalate v.toList}")
  let mut unused : Array String := #[]
  for i in [:names.size] do
    if (`OAI.NumberTheory.HeckeWeil.Money).isPrefixOf names[i]! then
      for ci in data[i]!.constants do
        if let .thmInfo _ := ci then
          let short := (ci.name.replacePrefix `OAI.NumberTheory.HeckeWeil.Money .anonymous).toString
          if !tagSites.contains short then unused := unused.push short
  let msg := s!"MONEYPROBE sites={sites.size}\nWIN {fmtMap winners}\nSCOPE {fmtMap scopeWins}\n" ++
    s!"PORT {fmtMap portfolios}\nBOOST {boostSites.size}: {" ".intercalate boostSites.toList}\n" ++
    s!"STRONG {strongSites.size}: {" ".intercalate strongSites.toList}\nTAGS {tagLine}\n" ++
    s!"RARE {rare}\nUNUSED {" ".intercalate unused.toList}"
  throwError msg

#!/usr/bin/env python3
"""live2.py DUMP ROOT_CONSTANT [OUT_PREFIX]

Reads a version-2 dump (scripts/claude/liveness/Dump.lean) and closes it from ROOT_CONSTANT twice:
  plain    every piece of a used declaration counts as used;
  fine     an argument counts only if the parameter, structure field or local variable it feeds is used.
Reports declarations and source lines nothing needs, and ranks unused parameters and fields by the declaration
lines that die with them.  With OUT_PREFIX writes
  PREFIX.ranges.tsv          module, first line, last line, live (plain), live (fine), kind, name
  PREFIX.unranged-live.tsv   live constants without a source range
  PREFIX.keys.tsv            unused parameters / fields of live declarations: lines, constants, kind, owner, name
"""
import sys, collections
dump, root = sys.argv[1], sys.argv[2]
outp = sys.argv[3] if len(sys.argv) > 3 else None

mods = {}; structs = {}
name = []; kind = []; mod = []; rng = []; pnames = {}
nodes = []          # per constant: dict node -> [refs, uses, edges]
meta = set(); lits = collections.defaultdict(list)
LOC = 1 << 26


def key(tok, c):
    t = tok[0]
    if t == 'f': return ('f', int(tok[1:]))
    if t == 'p':
        a, b = tok[1:].split('.'); return ('p', int(a) * 256 + int(b))
    return ('l', c * LOC + int(tok[1:]))


cur = None; node = None
with open(dump, encoding='utf-8') as f:
    for ln in f:
        ln = ln.rstrip('\n'); tag = ln[:1]
        if tag == 'C':
            _, i, k, m, a, b, n = ln.split(' ', 6)
            i = int(i)
            while len(name) <= i:
                name.append(None); kind.append(None); mod.append(None); rng.append((0, 0)); nodes.append({})
            name[i] = n; kind[i] = k; mod[i] = int(m); rng[i] = (int(a), int(b)); cur = i; node = None
        elif tag == 'N':
            node = nodes[cur].setdefault(int(ln[2:]), [(), (), []])
        elif tag == 'r':
            r, _, u = ln[1:].partition('|')
            node[0] = tuple(int(x) for x in r.split()); node[1] = tuple(key(x, cur) for x in u.split())
        elif tag == 'E':
            _, k, ch = ln.split(' ')
            node[2].append((key(k, cur), int(ch)))
        elif tag == 'P':
            p = ln.split(' '); pnames[cur] = p[2:]
        elif tag == 'x':
            meta.add(cur)
        elif tag == 'n':
            lits[cur].append(ln[2:])
        elif tag == 'M':
            _, i, n = ln.split(' ', 2); mods[int(i)] = n
        elif tag == 'S':
            p = ln.split(' ')
            structs[int(p[1])] = (int(p[2]), int(p[3]), int(p[4]), int(p[5]), p[6:])
N = len(name); ids = {n: i for i, n in enumerate(name) if n is not None}
if root not in ids: sys.exit(f'root {root} not in dump')

# names quoted by metaprograms: exact match, else every constant whose name ends with the quoted name
bylast = collections.defaultdict(list)
for n_, i_ in ids.items(): bylast[n_.rsplit('.', 1)[-1]].append(i_)
nlit = nres = 0
for c_, ls in lits.items():
    extra = set()
    for l_ in ls:
        nlit += 1
        if l_ in ids: extra.add(ids[l_]); continue
        for i_ in bylast.get(l_.rsplit('.', 1)[-1], ()):
            if name[i_].endswith('.' + l_): extra.add(i_)
    if extra:
        nres += len(extra)
        nd = nodes[c_].setdefault(0, [(), (), []])
        nd[0] = tuple(set(nd[0]) | extra)
roots = [ids[root]] + sorted(meta)
print(f'constants {len(ids)}; metaprogram constants kept as roots {len(meta)}; quoted names {nlit} -> {nres} references')


def closure(fine):
    liveC = bytearray(N); liveK = set(); liveN = [set() for _ in range(N)]
    waiting = collections.defaultdict(list)
    nstack = []

    def const(c):
        if not liveC[c]:
            liveC[c] = 1
            if fine: nstack.append((c, 0))
            else: nstack.extend((c, k) for k in nodes[c])
    for r in roots: const(r)
    while nstack:
        c, k = nstack.pop()
        if k in liveN[c]: continue
        liveN[c].add(k)
        nd = nodes[c].get(k)
        if nd is None: continue
        for r in nd[0]: const(r)
        for u in nd[1]:
            if u not in liveK:
                liveK.add(u)
                for w in waiting.pop(u, ()): nstack.append(w)
        if fine:
            for cond, ch in nd[2]:
                if cond in liveK: nstack.append((c, ch))
                else: waiting[cond].append((c, ch))
    return liveC, liveK, liveN, waiting


plain, _, _, _ = closure(False)
fine, liveK, liveN, waiting = closure(True)
ranged = [i for i in range(N) if name[i] is not None and rng[i][0] > 0]


def lines(live):
    cover = collections.defaultdict(lambda: [0, 0])
    for i in ranged:
        a, b = rng[i]; l = live[i]
        for ln in range(a, b + 1):
            c = cover[(mod[i], ln)]; c[1] = 1
            if l: c[0] = 1
    return len(cover), sum(1 for c in cover.values() if not c[0]), cover


tot, dead_plain, _ = lines(plain)
_, dead_fine, cov = lines(fine)
print(f'declaration lines {tot}')
print(f'plain: live constants {sum(plain)}, dead ranged declarations {sum(1 for i in ranged if not plain[i])}, dead lines {dead_plain}')
print(f'fine:  live constants {sum(fine)}, dead ranged declarations {sum(1 for i in ranged if not fine[i])}, dead lines {dead_fine}')
area = collections.Counter()
for (m, ln), v in cov.items():
    if not v[0]: area['.'.join(mods.get(m, '?').split('.')[:4])] += 1
print('dead lines by area (fine):')
for k, v in area.most_common(25): print(f'  {v:8d} {k}')

# unused keys of live declarations, ranked by what would die with them
linecount = [max(0, rng[i][1] - rng[i][0] + 1) if rng[i][0] > 0 else 0 for i in range(N)]
field_owner = {}
for sidc, s in structs.items():
    for j in range(s[3]): field_owner[sidc * 4096 + j] = (s[0], s[4][j] if j < len(s[4]) else str(j))
rank = []
for k, ws in waiting.items():
    if k in liveK or k[0] == 'l': continue
    seen = set(); st = []
    for c, ch in ws:
        st.append((c, ch))
    seenN = set()
    while st:
        c, ch = st.pop()
        if (c, ch) in seenN or ch in liveN[c]: continue
        seenN.add((c, ch))
        nd = nodes[c].get(ch)
        if nd is None: continue
        for r in nd[0]:
            if not fine[r] and r not in seen:
                seen.add(r); st.extend((r, k2) for k2 in nodes[r])
        for _, ch2 in nd[2]: st.append((c, ch2))
    w = sum(linecount[c] for c in seen)
    if k[0] == 'f':
        owner, nm = field_owner.get(k[1], (None, '?'))
        rank.append((w, len(seen), 'field', name[owner] if owner is not None else '?', nm, len(ws)))
    else:
        cid, j = divmod(k[1], 256)
        pn = pnames.get(cid, [])
        rank.append((w, len(seen), 'param', name[cid], pn[j] if j < len(pn) else str(j), len(ws)))
rank.sort(reverse=True)
nparam = sum(1 for r in rank if r[2] == 'param'); nfield = len(rank) - nparam
print(f'unused but supplied: {nparam} parameters, {nfield} fields; top by declaration lines that die with them:')
for w, n, kd, own, nm, np_ in rank[:80]: print(f'  {w:7d} {n:6d}  {kd} {own} :: {nm}  ({np_} suppliers)')
# local dead code inside live proofs
ldead = sum(len(ws) for k, ws in waiting.items() if k[0] == 'l' and k not in liveK)
print(f'let/have values inside live declarations that nothing uses: {ldead}')
if outp:
    with open(outp + '.ranges.tsv', 'w') as f:
        for i in ranged:
            f.write(f'{mods.get(mod[i])}\t{rng[i][0]}\t{rng[i][1]}\t{int(bool(plain[i]))}\t{kind[i]}\t{name[i]}\t{int(bool(fine[i]))}\n')
    with open(outp + '.unranged-live.tsv', 'w') as f:
        for i in range(N):
            if name[i] is not None and rng[i][0] <= 0 and plain[i]: f.write(f'{mods.get(mod[i])}\t{kind[i]}\t{name[i]}\n')
    with open(outp + '.keys.tsv', 'w') as f:
        for w, n, kd, own, nm, np_ in rank: f.write(f'{w}\t{n}\t{kd}\t{own}\t{nm}\t{np_}\n')

# The 11-by-11 region above can be subdivided into various states.
# A “state” is a connected group of 1 or more squares that is symmetric in some way, be it via rotation or reflection.
# If every nontrivial rotation or reflection of the plane that takes a state to itself leaves exactly 1 of its squares fixed, then that square is its capitol.
# (So, for example, a 1-by-3 region has no capitol, nor does the “X” pentomino.)

# The cost of traveling from one square to an orthogonally adjacent square in this nation is equal to the size (i.e. number of squares) of the state you are travelling in,
# or, if travelling between two states, the lesser of the two states’ sizes.
# A number in a cell (below) denotes the lowest cost of travelling from the numbered square to any state capitol.

# After determining the shapes of the states, label each cell with the size of the state it is in.
# Compute the sum of these values in each row,
# and submit as your answer the sum of the squares of these row sums (as in the example).

#%%

# So all 0 -> a capitol
# 1 -> A state of size 1 in the orthogonally adjacent cells.

#%%
from ortools.sat.python import cp_model

EXAMPLE = (5, {(0, 0): 12, (0, 4): 17, (1, 0): 8, (1, 2): 6, (1, 3): 3, (3, 1): 7,
               (3, 2): 6, (3, 4): 10, (4, 0): 25, (4, 4): 0})
EXAMPLE_SIZES = [[7, 4, 4, 11, 11], [7, 4, 4, 3, 11], [7, 7, 3, 3, 11],
                 [11, 7, 7, 7, 11], [11, 11, 11, 11, 11]]
PUZZLE = (11, {
    (0, 1): 8, (0, 2): 4, (0, 5): 11, (0, 9): 5, (1, 7): 11,
    (2, 2): 7, (2, 5): 1, (2, 10): 14,
    (3, 0): 28, (3, 3): 51, (3, 6): 1, (3, 8): 6,
    (4, 1): 22, (4, 8): 4, (4, 10): 1,
    (5, 3): 15, (5, 5): 10, (5, 7): 0,
    (6, 0): 11, (6, 2): 11, (6, 8): 9,
    (7, 2): 17, (7, 4): 14, (7, 7): 10, (7, 10): 13,
    (8, 0): 30, (8, 5): 6, (8, 8): 45, (9, 3): 10,
    (10, 1): 26, (10, 5): 0, (10, 8): 77, (10, 9): 61,
})


WORKERS = 4  # keep the machine usable


def build(n, clues):
    m = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(n)]
    idx = {p: i for i, p in enumerate(cells)}
    N = len(cells)
    edges = [(idx[(r, c)], idx[(r + dr, c + dc)]) for r, c in cells
             for dr, dc in ((0, 1), (1, 0)) if r + dr < n and c + dc < n]
    nbrs = {i: [] for i in range(N)}  # i -> [(j, edge index)]
    for e, (u, v) in enumerate(edges):
        nbrs[u].append((v, e))
        nbrs[v].append((u, e))

    # 1. labels: lab[x] = root of x's state: its capitol if it has one, else its lowest-index cell
    maycap = [clues.get(p, 0) == 0 for p in cells]
    cap = [m.NewBoolVar(f"cap{x}") for x in range(N)]
    a = [{L: m.NewBoolVar("") for L in range(N) if L <= x or maycap[L]} for x in range(N)]  # lab[x] == L
    lab = []
    for x in range(N):
        m.AddExactlyOne(a[x].values())
        lab.append(m.NewIntVarFromDomain(cp_model.Domain.FromValues(sorted(a[x])), f"lab{x}"))
        m.Add(lab[x] == sum(L * b for L, b in a[x].items()))
        for L, b in a[x].items():
            if L != x:
                m.AddImplication(b, a[L][L])
            if L > x:
                m.AddImplication(b, cap[L])
    same = [m.NewBoolVar(f"same{e}") for e in range(len(edges))]
    for e, (u, v) in enumerate(edges):
        for L in a[u].keys() | a[v].keys():
            if L in a[u] and L in a[v]:
                m.AddBoolOr([same[e].Not(), a[u][L].Not(), a[v][L]])
                m.AddBoolOr([same[e].Not(), a[v][L].Not(), a[u][L]])
                m.AddBoolOr([same[e], a[u][L].Not(), a[v][L].Not()])
            else:
                m.AddImplication(same[e], (a[u] if L in a[u] else a[v])[L].Not())

    # 2. connectivity
    depth = [m.NewIntVar(0, N - 1, f"dep{x}") for x in range(N)]
    for x in range(N):
        m.Add(depth[x] == 0).OnlyEnforceIf(a[x][x])
        m.Add(depth[x] >= 1).OnlyEnforceIf(a[x][x].Not())
        ps = []
        for y, e in nbrs[x]:
            p = m.NewBoolVar("")
            m.AddImplication(p, same[e])
            m.Add(depth[y] < depth[x]).OnlyEnforceIf(p)
            ps.append(p)
        m.AddBoolOr(ps + [a[x][x]])

    # 3. sizes
    sz = [m.NewIntVar(1, N, f"sz{x}") for x in range(N)]
    for L in range(N):
        m.Add(sz[L] == sum(a[x][L] for x in range(N) if L in a[x])).OnlyEnforceIf(a[L][L])
    for e, (u, v) in enumerate(edges):
        m.Add(sz[u] == sz[v]).OnlyEnforceIf(same[e])

    # 4. symmetry: each state picks one nontrivial lattice symmetry op (doubled coords):
    # R(Qr,Qc) 180-rotation about (Qr/2,Qc/2); V(Qc)/H(Qr) mirrors; D(r-c)/A(r+c) diagonals.
    # 90-degree rotations imply 180, so these cover every symmetry. Holes need no special case.
    MAPS = {"R": lambda k, r, c: (k[0] - r, k[1] - c), "V": lambda k, r, c: (r, k - c),
            "H": lambda k, r, c: (k - r, c), "D": lambda k, r, c: (c + k, r - k),
            "A": lambda k, r, c: (k - c, k - r)}
    M = 2 * n - 1
    ops = ([("R", (i, j)) for i in range(M) for j in range(M)] + [("V", q) for q in range(M)]
           + [("H", q) for q in range(M)] + [("D", k) for k in range(1 - n, n)] + [("A", k) for k in range(M)])

    def image(g, x):
        return idx.get(MAPS[g[0]](g[1], *cells[x]))

    # State S uses op g: the boundary pattern is g-invariant at every cell of S (pure clauses),
    # so g(S) is a whole state; and the root's image lies in S, so g(S) = S.
    eid = {(u, v): e for e, (u, v) in enumerate(edges)}
    o = [{} for _ in range(N)]  # o[x][g]: x's state uses op g
    for x in range(N):
        for g in ops:
            if image(g, x) is not None:
                o[x][g] = m.NewBoolVar("")
        m.AddExactlyOne(o[x].values())
    for x in range(N):
        for g, b in o[x].items():
            gx = image(g, x)
            m.AddImplication(b, o[gx][g])
            m.AddBoolOr([b.Not(), a[x][x].Not()] + ([a[gx][x]] if x in a[gx] else []))
            for y, e in nbrs[x]:
                gy = image(g, y)
                if gy is None:
                    m.AddBoolOr([b.Not(), same[e].Not()])
                    continue
                f = eid[(min(gx, gy), max(gx, gy))]
                m.AddBoolOr([b.Not(), same[e].Not(), same[f]])
                m.AddBoolOr([b.Not(), same[f].Not(), same[e]])
    for e, (u, v) in enumerate(edges):
        for p, q in ((u, v), (v, u)):
            for g, b in o[p].items():
                if g in o[q]:
                    m.AddBoolOr([same[e].Not(), b.Not(), o[q][g]])
                else:
                    m.AddBoolOr([same[e].Not(), b.Not()])

    # 5. capitol. If the chosen op passes through X and fixes only X, every symmetry fixes X,
    # so X is the capitol (and root) unless another mirror through X fixing more state cells
    # also holds: claiming the capitol requires a pair (y, h(y)) split by the state for each
    # such mirror h. A capitol-less state can always pick an op fixing 0 or 2+ cells instead.
    eqb = {}

    def eq(x, y):
        k = (min(x, y), max(x, y))
        if k not in eqb:
            b = eqb[k] = m.NewBoolVar("")
            m.Add(lab[x] == lab[y]).OnlyEnforceIf(b)
            m.Add(lab[x] != lab[y]).OnlyEnforceIf(b.Not())
        return eqb[k]

    for X in range(N):
        if not maycap[X]:
            m.Add(cap[X] == 0)
            continue
        m.AddImplication(cap[X], a[X][X])
        r, c = cells[X]
        thru = [("R", (2 * r, 2 * c)), ("V", 2 * c), ("H", 2 * r), ("D", r - c), ("A", r + c)]
        axis = {g: [eq(X, y) for y in range(N) if y != X and image(g, y) == y] for g in thru}
        cgs = []
        for g in thru:
            cg = m.NewBoolVar("")
            m.AddImplication(cg, o[X][g])
            for b in axis[g]:
                m.AddImplication(cg, b.Not())
            m.AddBoolOr([o[X][g].Not(), cg] + axis[g])
            m.AddImplication(cg, cap[X])
            cgs.append(cg)
        m.AddBoolOr([cap[X].Not()] + cgs)
        for h in thru[1:]:
            if not axis[h]:
                continue
            need = m.NewBoolVar("")
            for b in axis[h]:
                m.AddBoolOr([cap[X].Not(), b.Not(), need])
            wit = []
            for y in range(N):
                hy = image(h, y)
                if hy is None:
                    wit.append(a[y][X])
                elif y < hy:
                    p = m.NewBoolVar("")
                    m.AddBoolOr([p.Not(), a[y][X], a[hy][X]])
                    m.AddBoolOr([p.Not(), a[y][X].Not(), a[hy][X].Not()])
                    wit.append(p)
            m.AddBoolOr([need.Not()] + wit)

    # 6. distances
    d = [m.NewIntVar(0, N * N, f"d{x}") for x in range(N)]
    w = []
    for e, (u, v) in enumerate(edges):
        we = m.NewIntVar(1, N, f"w{e}")
        m.AddMinEquality(we, [sz[u], sz[v]])
        w.append(we)
    for x in range(N):
        m.Add(d[x] == 0).OnlyEnforceIf(cap[x])
        m.Add(d[x] >= 1).OnlyEnforceIf(cap[x].Not())
        eqs = []
        for y, e in nbrs[x]:
            m.Add(d[x] <= d[y] + w[e])
            q = m.NewBoolVar("")
            m.Add(d[x] == d[y] + w[e]).OnlyEnforceIf(q)
            eqs.append(q)
        m.AddBoolOr(eqs + [cap[x]])
    for p, val in clues.items():
        m.Add(d[idx[p]] == val)
    return m, dict(lab=lab, sz=sz, d=d, cap=cap, same=same, edges=edges, o=o)


def show(n, sizes, root, caps, dist, t):
    syms = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    lab = {L: syms[i % len(syms)] for i, L in enumerate(dict.fromkeys(root))}
    print(f"== solution ({t:.1f}s); * = capitol")
    for r in range(n):
        print(" ".join(lab[root[x]] + ("*" if x in caps else " ") for x in range(r * n, r * n + n)))
    print("sizes:")
    for r in range(n):
        print(" ".join(f"{v:3}" for v in sizes[r * n:(r + 1) * n]))
    print("distances:")
    for r in range(n):
        print(" ".join(f"{v:4}" for v in dist[r * n:(r + 1) * n]))
    rows = [sum(sizes[r * n:(r + 1) * n]) for r in range(n)]
    print("row sums:", rows)
    print("answer:", sum(x * x for x in rows))


def solve(n, clues, max_solutions=2):
    """Solve, then exclude each found sizes grid and re-solve to check uniqueness."""
    m, V = build(n, clues)
    N = n * n
    found = []
    while len(found) < max_solutions:
        s = cp_model.CpSolver()
        s.parameters.num_workers = WORKERS
        st = s.Solve(m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(f"-- no further solution ({s.StatusName(st)}, {s.WallTime():.1f}s)")
            break
        sizes = [s.Value(v) for v in V["sz"]]
        root = [s.Value(v) for v in V["lab"]]
        caps = {x for x in range(N) if s.Value(V["cap"][x])}
        show(n, sizes, root, caps, [s.Value(v) for v in V["d"]], s.WallTime())
        print("independent check:", "PASS" if verify(n, root, clues) else "FAIL")
        found.append([sizes[r * n:(r + 1) * n] for r in range(n)])
        diff = []
        for x, val in enumerate(sizes):
            b = m.NewBoolVar("")
            m.Add(V["sz"][x] != val).OnlyEnforceIf(b)
            diff.append(b)
        m.AddBoolOr(diff)
    return found


def check_hole():
    """Rotation-only pinwheel ring P around a hole (monomino M) must be accepted."""
    lab = ["BPCCC", "BPPPP", "BPMPD", "PPPPD", "EEEPD"]
    m, V = build(5, {})
    for e, (u, v) in enumerate(V["edges"]):
        m.Add(V["same"][e] == int(lab[u // 5][u % 5] == lab[v // 5][v % 5]))
    s = cp_model.CpSolver()
    assert s.Solve(m) in (cp_model.OPTIMAL, cp_model.FEASIBLE), "hole state rejected"


def metrics(n, root):
    """Independent rules check: (sizes, capitols, distances) of a layout, or None if invalid."""
    import heapq
    states = {}
    for x, L in enumerate(root):
        states.setdefault(L, set()).add(divmod(x, n))
    size, capitols = {}, []
    for S in states.values():
        stack, seen = [next(iter(S))], set()
        while stack:
            r, c = stack.pop()
            if (r, c) in seen:
                continue
            seen.add((r, c))
            stack += [p for p in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)) if p in S]
        if seen != S:
            return None  # not connected
        r0, r1 = min(r for r, _ in S), max(r for r, _ in S)
        c0, c1 = min(c for _, c in S), max(c for _, c in S)
        maps = [lambda r, c: (r0 + r1 - r, c0 + c1 - c), lambda r, c: (r, c0 + c1 - c),
                lambda r, c: (r0 + r1 - r, c), lambda r, c: (c + r0 - c0, r - r0 + c0),
                lambda r, c: (r0 + c1 - c, r0 + c1 - r)]
        syms = [f for f in maps if {f(*p) for p in S} == S]
        if not syms:
            return None  # not symmetric
        fixed = [{p for p in S if f(*p) == p} for f in syms]
        if all(len(F) == 1 for F in fixed) and len(set.union(*fixed)) == 1:
            capitols += list(fixed[0])
        for p in S:
            size[p] = len(S)
    dist = {p: 0 for p in capitols}
    pq = [(0, p) for p in capitols]
    while pq:
        dd, (r, c) = heapq.heappop(pq)
        if dd > dist[(r, c)]:
            continue
        for q in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
            if q in size:
                nd = dd + min(size[(r, c)], size[q])
                if nd < dist.get(q, 1 << 30):
                    dist[q] = nd
                    heapq.heappush(pq, (nd, q))
    return size, capitols, dist


def verify(n, root, clues):
    res = metrics(n, root)
    return res is not None and all(res[2].get(p) == v for p, v in clues.items())


def answer(grid):
    return sum(sum(row) ** 2 for row in grid)


#%%
# Hypothesis testing: fix parts of the layout, solve fast. Spec tokens:
#   state:K:r,c:r,c...  cells in one state of size K     cap:r,c  capitol
#   size:r,c:K          state size at a cell             op:r,c:D:0  state symmetry
#   or a name from HYP
HYP = {
    "M5A": "size:5,10:1",
    "CORR": "state:37:3,3:4,4:4,5:4,6:4,7:4,8:5,4:6,4:7,4:8,4",
    "K": "state:3:10,5:10,4:9,5",
    "PENT": "state:5:5,7:5,5:5,6:6,7:7,7",
    "RING": "state:10:1,6:1,5:1,7:2,5:2,7:3,5:3,6:3,7 size:2,6:1",
    "GIANT": "state:37:3,3:3,4:10,6:10,7:10,8:8,8",
    "GIANT2": "state:37:3,3:2,3:3,2:3,4:10,6:10,7:10,8:7,8:8,7:8,8:6,10:7,10",
    "W2": "state:7:1,2:1,0:1,1:1,3:1,4:2,0:2,4 cap:1,2 state:4:0,0:0,1:0,2:0,3",
    "W4": "state:7:1,2:0,0:1,0:1,1:1,3:1,4:2,4 cap:1,2 state:4:0,1:0,2:0,3:0,4",
    "W5": "state:7:1,2:0,4:1,0:1,1:1,3:1,4:2,0 cap:1,2 state:4:0,0:0,1:0,2:0,3",
}


def hyp(tokens, time_limit=120):
    n, clues = PUZZLE
    m, V = build(n, clues)
    cell = lambda p: (lambda r, c: r * n + c)(*map(int, p.split(",")))
    specs = [s for t in tokens for s in HYP.get(t, t).split()]
    for spec in specs:
        kind, *args = spec.split(":")
        if kind == "state":
            xs = [cell(p) for p in args[1:]]
            m.Add(V["sz"][xs[0]] == int(args[0]))
            for x in xs[1:]:
                m.Add(V["lab"][x] == V["lab"][xs[0]])
        elif kind == "size":
            m.Add(V["sz"][cell(args[0])] == int(args[1]))
        elif kind == "cap":
            m.Add(V["cap"][cell(args[0])] == 1)
        elif kind == "op":  # op:r,c:R:Qr,Qc | op:r,c:D:k  (doubled coords, as in build)
            k = tuple(map(int, args[2].split(","))) if args[1] == "R" else int(args[2])
            m.Add(V["o"][cell(args[0])][(args[1], k)] == 1)
    s = cp_model.CpSolver()
    s.parameters.num_workers = WORKERS
    s.parameters.max_time_in_seconds = time_limit
    st = s.Solve(m)
    print(" ".join(tokens), "->", s.StatusName(st), f"{s.WallTime():.0f}s", flush=True)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        root = [s.Value(v) for v in V["lab"]]
        show(n, [s.Value(v) for v in V["sz"]], root, {x for x in range(n * n) if s.Value(V["cap"][x])},
             [s.Value(v) for v in V["d"]], s.WallTime())
        print("independent check:", "PASS" if verify(n, root, clues) else "FAIL")
    return s.StatusName(st)


#%%
if __name__ == "__main__":
    import sys
    if sys.argv[1:2] == ["hyp"]:  # python capitols.py hyp [TL=secs] TOKEN...
        tl = [int(a[3:]) for a in sys.argv if a.startswith("TL=")]
        hyp([a for a in sys.argv[2:] if not a.startswith("TL=")], *tl)
        sys.exit()
    check_hole()
    print("### hole check OK")
    print("### example")
    ex = solve(*EXAMPLE)
    assert ex == [EXAMPLE_SIZES] and answer(ex[0]) == 8045, "example mismatch"
    print("### example OK")
    if "--example" not in sys.argv:
        print("### puzzle")
        sols = solve(*PUZZLE)
        print("### UNIQUE" if len(sols) == 1 else f"### {len(sols)} solutions found")

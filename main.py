import os
import sys

# Futoshiki solver: bitmask domains, queue-driven propagation
# (singleton elimination + inequality bounds through empty cells),
# row/column deductions (hidden singles/pairs/triples, naked
# pairs/triples) on dirty units only, static bounds from inequality
# chains, MRV branching with least-constraining value order, and
# root probing when plain search exceeds a node budget.

POP = [0] * 512
LOW = [0] * 512
HIGH = [0] * 512
BITS = [()] * 512
for _m in range(1, 512):
    POP[_m] = bin(_m).count("1")
    LOW[_m] = (_m & -_m).bit_length() - 1
    HIGH[_m] = _m.bit_length() - 1
    BITS[_m] = tuple(v for v in range(1, 10) if (_m >> v) & 1)

DIG = ["", "1", "2", "3", "4", "5", "6", "7", "8"]


class _Budget(Exception):
    pass


def _structure(n):
    m = n * n
    peers = []
    for c in range(m):
        r, col = divmod(c, n)
        base = r * n
        ps = [base + k for k in range(n) if k != col]
        ps += [k * n + col for k in range(n) if k != r]
        peers.append(tuple(ps))
    units = [tuple(r * n + k for k in range(n)) for r in range(n)]
    units += [tuple(k * n + col for k in range(n)) for col in range(n)]
    cell_units = [(c // n, n + c % n) for c in range(m)]
    return peers, units, cell_units


_STRUCT = {}


def _solve(n, givens, ineqs, cap=1):
    st = _STRUCT.get(n)
    if st is None:
        st = _structure(n)
        _STRUCT[n] = st
    peers, units, cell_units = st
    m = n * n
    nunits = 2 * n
    full = (1 << (n + 1)) - 2

    gt = [[] for _ in range(m)]
    lt = [[] for _ in range(m)]
    for a, b in ineqs:
        gt[a].append(b)
        lt[b].append(a)
    # Static bounds: longest inequality chain below / above each cell,
    # via a topological order of the inequality DAG.
    indeg = [len(lt[c]) for c in range(m)]
    order = []
    stack = [c for c in range(m) if indeg[c] == 0]
    while stack:
        c = stack.pop()
        order.append(c)
        for b in gt[c]:
            indeg[b] -= 1
            if indeg[b] == 0:
                stack.append(b)
    down = [0] * m
    for c in order:
        d = down[c] + 1
        for b in gt[c]:
            if down[b] < d:
                down[b] = d
    up = [0] * m
    for c in reversed(order):
        u = up[c] + 1
        for a in lt[c]:
            if up[a] < u:
                up[a] = u
    dom = [0] * m
    for c in range(m):
        lo = down[c] + 1
        hi = n - up[c]
        if lo > hi:
            return []
        dom[c] = ((1 << (hi + 1)) - 1) ^ ((1 << lo) - 1)
    for c in range(m):
        g = givens[c]
        if g:
            dom[c] = 1 << g

    def basic_prop(dm, seed, peers=peers, gt=gt, lt=lt, LOW=LOW, HIGH=HIGH):
        # Returns list of cells whose domain shrank, or None on failure.
        stack = list(seed)
        inq = bytearray(m)
        for c in stack:
            inq[c] = 1
        changed = []
        while stack:
            c = stack.pop()
            inq[c] = 0
            d = dm[c]
            if d == 0:
                return None
            if d & (d - 1) == 0:
                for p in peers[c]:
                    dp = dm[p]
                    if dp & d:
                        nd = dp & ~d
                        if nd == 0:
                            return None
                        dm[p] = nd
                        changed.append(p)
                        if not inq[p]:
                            stack.append(p)
                            inq[p] = 1
            lo = LOW[d]
            hi = HIGH[d]
            keep_gt = ~((1 << (lo + 1)) - 1)
            for b in gt[c]:
                db = dm[b]
                nd = db & keep_gt
                if nd != db:
                    if nd == 0:
                        return None
                    dm[b] = nd
                    changed.append(b)
                    if not inq[b]:
                        stack.append(b)
                        inq[b] = 1
            keep_lt = (1 << hi) - 1
            for a in lt[c]:
                da = dm[a]
                nd = da & keep_lt
                if nd != da:
                    if nd == 0:
                        return None
                    dm[a] = nd
                    changed.append(a)
                    if not inq[a]:
                        stack.append(a)
                        inq[a] = 1
        return changed

    def scan_unit(dm, unit, POP=POP, BITS=BITS):
        # One row/column: hidden singles/pairs/triples, naked pairs/triples.
        # Returns (ok, changed_cells).
        changed = []
        once = 0
        twice = 0
        thrice = 0
        four = 0
        for c in unit:
            d = dm[c]
            four |= thrice & d
            thrice |= twice & d
            twice |= once & d
            once |= d
        if once != full:
            return False, changed
        count1 = once & ~twice
        count2 = twice & ~thrice
        count3 = thrice & ~four
        if count1:
            for v in BITS[count1]:
                bit = 1 << v
                for c in unit:
                    if dm[c] & bit:
                        if dm[c] != bit:
                            dm[c] = bit
                            changed.append(c)
                        break
                else:
                    return False, changed
        # Position masks for values confined to 2 or 3 cells.
        cand = count2 | count3
        if cand:
            pos = {}
            for idx in range(n):
                d = dm[unit[idx]] & cand
                if d:
                    bit_i = 1 << idx
                    for v in BITS[d]:
                        pos[v] = pos.get(v, 0) | bit_i
            for v in BITS[cand]:
                pm = pos.get(v, 0)
                if pm == 0:
                    return False, changed
                if POP[pm] == 1:
                    c = unit[LOW[pm]]
                    bit = 1 << v
                    if dm[c] != bit:
                        dm[c] = bit
                        changed.append(c)
            # Hidden pairs: two values sharing the same 2 cells.
            conf = {}
            for v in BITS[count2]:
                pm = pos[v]
                if POP[pm] == 2:
                    e = conf.get(pm)
                    if e is None:
                        conf[pm] = [v]
                    else:
                        e.append(v)
            for pm, vs in conf.items():
                if len(vs) > 2:
                    return False, changed
                if len(vs) == 2:
                    keep = (1 << vs[0]) | (1 << vs[1])
                    mm = pm
                    while mm:
                        b = mm & -mm
                        mm ^= b
                        c = unit[b.bit_length() - 1]
                        dc = dm[c]
                        nd = dc & keep
                        if nd != dc:
                            if nd == 0:
                                return False, changed
                            dm[c] = nd
                            changed.append(c)
            # Hidden triples: three values whose cells union to 3.
            cvals = BITS[cand]
            if len(cvals) >= 3:
                lc = len(cvals)
                for i in range(lc):
                    vi = cvals[i]
                    pi = pos[vi]
                    for j in range(i + 1, lc):
                        vj = cvals[j]
                        pij = pi | pos[vj]
                        if POP[pij] > 3:
                            continue
                        for l in range(j + 1, lc):
                            vl = cvals[l]
                            u = pij | pos[vl]
                            if POP[u] == 3:
                                keep = (1 << vi) | (1 << vj) | (1 << vl)
                                mm = u
                                while mm:
                                    b = mm & -mm
                                    mm ^= b
                                    c = unit[b.bit_length() - 1]
                                    dc = dm[c]
                                    nd = dc & keep
                                    if nd != dc:
                                        if nd == 0:
                                            return False, changed
                                        dm[c] = nd
                                        changed.append(c)
        # Naked pairs and triples among cells with 2..3 candidates.
        small = []
        for c in unit:
            d = dm[c]
            pc = POP[d]
            if pc == 2 or pc == 3:
                small.append(d)
        if len(small) >= 2:
            paircount = {}
            for d in small:
                if POP[d] == 2:
                    paircount[d] = paircount.get(d, 0) + 1
            subsets = []
            for mask, k in paircount.items():
                if k > 2:
                    return False, changed
                if k == 2:
                    subsets.append(mask)
            if len(small) >= 3:
                ls = len(small)
                for i in range(ls):
                    di = small[i]
                    for j in range(i + 1, ls):
                        dij = di | small[j]
                        if POP[dij] > 3:
                            continue
                        for l in range(j + 1, ls):
                            u = dij | small[l]
                            if POP[u] == 3 and u not in subsets:
                                subsets.append(u)
            for mask in subsets:
                for c in unit:
                    dc = dm[c]
                    if dc & mask and dc & ~mask:
                        nd = dc & ~mask
                        if nd == 0:
                            return False, changed
                        dm[c] = nd
                        changed.append(c)
        return True, changed

    def dirty_units(cells, cell_units=cell_units):
        seen = bytearray(nunits)
        out = []
        for c in cells:
            u1, u2 = cell_units[c]
            if not seen[u1]:
                seen[u1] = 1
                out.append(u1)
            if not seen[u2]:
                seen[u2] = 1
                out.append(u2)
        return out

    def full_prop(dm, seed, units=units, cell_units=cell_units):
        changed = basic_prop(dm, seed)
        if changed is None:
            return False
        uq = dirty_units(seed + changed)
        inq = bytearray(nunits)
        for u in uq:
            inq[u] = 1
        head = 0
        while head < len(uq):
            u = uq[head]
            head += 1
            inq[u] = 0
            ok, uchanged = scan_unit(dm, units[u])
            if not ok:
                return False
            if uchanged:
                bchanged = basic_prop(dm, uchanged)
                if bchanged is None:
                    return False
                for c in uchanged:
                    u1, u2 = cell_units[c]
                    if not inq[u1]:
                        inq[u1] = 1
                        uq.append(u1)
                    if not inq[u2]:
                        inq[u2] = 1
                        uq.append(u2)
                for c in bchanged:
                    u1, u2 = cell_units[c]
                    if not inq[u1]:
                        inq[u1] = 1
                        uq.append(u1)
                    if not inq[u2]:
                        inq[u2] = 1
                        uq.append(u2)
        return True

    def search(dm, out, budget, POP=POP, BITS=BITS, peers=peers, gt=gt, lt=lt):
        if budget is not None:
            budget[0] -= 1
            if budget[0] < 0:
                raise _Budget()
        best = -1
        bestpc = 99
        bestscore = -1.0
        for c in range(m):
            pc = POP[dm[c]]
            if pc > 1 and pc <= bestpc:
                dd = 0
                for p in peers[c]:
                    if POP[dm[p]] > 1:
                        dd += 1
                for p in gt[c]:
                    if POP[dm[p]] > 1:
                        dd += 1
                for p in lt[c]:
                    if POP[dm[p]] > 1:
                        dd += 1
                score = dd / pc
                if pc < bestpc or score > bestscore:
                    best = c
                    bestpc = pc
                    bestscore = score
        if best < 0:
            out.append([LOW[dm[c]] for c in range(m)])
            return len(out) >= cap
        vals = BITS[dm[best]]
        if len(vals) > 2:
            # Least-constraining value first.
            scored = []
            for v in vals:
                bit = 1 << v
                s = 0
                for p in peers[best]:
                    if dm[p] & bit:
                        s += 1
                scored.append((s, v))
            scored.sort()
            vals = [v for _, v in scored]
        for v in vals:
            nd = dm[:]
            nd[best] = 1 << v
            if full_prop(nd, [best]):
                if search(nd, out, budget):
                    return True
        return False

    def probe(dm):
        while True:
            changed_cells = []
            for c in range(m):
                d = dm[c]
                if d & (d - 1) == 0:
                    continue
                for v in BITS[d]:
                    nd = dm[:]
                    nd[c] = 1 << v
                    if not full_prop(nd, [c]):
                        dm[c] &= ~(1 << v)
                        if dm[c] == 0:
                            return False
                        changed_cells.append(c)
            if not changed_cells:
                return True
            if not full_prop(dm, changed_cells):
                return False

    if not full_prop(dom, list(range(m))):
        return []
    out = []
    try:
        search(dom, out, [400])
    except _Budget:
        out = []
        if not probe(dom):
            return []
        search(dom, out, None)
    return out


def solve_batch(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    pos = 0
    t = nums[pos]
    pos += 1
    parts = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        m = n * n
        givens = nums[pos:pos + m]
        pos += m
        ineqs = []
        for _ in range(k):
            r1 = nums[pos]
            c1 = nums[pos + 1]
            r2 = nums[pos + 2]
            c2 = nums[pos + 3]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        sols = _solve(n, givens, ineqs, 1)
        grid = sols[0]
        for r in range(n):
            base = r * n
            parts.append(" ".join(DIG[grid[base + c]] for c in range(n)))
    return ("\n".join(parts) + "\n").encode()


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = []
    try:
        names = sorted(x for x in os.listdir(indir) if x.endswith(".in"))
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join(indir, name), "rb") as f:
            data = f.read()
        out = solve_batch(data)
        os.makedirs(outdir, exist_ok=True)
        with open(os.path.join(outdir, name[:-3] + ".out"), "wb") as f:
            f.write(out)
    else:
        data = sys.stdin.buffer.read()
        if data:
            sys.stdout.buffer.write(solve_batch(data))


if __name__ == "__main__":
    main()

import os
import sys

sys.setrecursionlimit(10000)

_STRUCT = {}


def struct(n):
    s = _STRUCT.get(n)
    if s is None:
        peers = []
        for r in range(n):
            for c in range(n):
                ps = []
                base = r * n
                for k in range(n):
                    if k != c:
                        ps.append(base + k)
                    if k != r:
                        ps.append(k * n + c)
                peers.append(tuple(ps))
        units = []
        for r in range(n):
            units.append(tuple(r * n + c for c in range(n)))
        for c in range(n):
            units.append(tuple(r * n + c for r in range(n)))
        units_of = tuple((i // n, n + i % n) for i in range(n * n))
        s = (tuple(peers), tuple(units), units_of)
        _STRUCT[n] = s
    return s


def solve(n, givens, ineqs):
    m = n * n
    full = (1 << n) - 1
    peers, units, units_of = struct(n)

    less = [[] for _ in range(m)]
    greater = [[] for _ in range(m)]
    for a, b in ineqs:
        less[a].append(b)
        greater[b].append(a)
    less = [tuple(x) for x in less]
    greater = [tuple(x) for x in greater]
    deg = [len(less[i]) + len(greater[i]) for i in range(m)]

    # Static bounds from inequality chains: lo = 1 + longest chain of
    # smaller predecessors, hi = n - longest chain of greater successors.
    lo = [1] * m
    hi = [n] * m
    for _ in range(m):
        changed = False
        for a, b in ineqs:
            if lo[b] < lo[a] + 1:
                lo[b] = lo[a] + 1
                changed = True
            if hi[a] > hi[b] - 1:
                hi[a] = hi[b] - 1
                changed = True
        if not changed:
            break

    dom0 = []
    for i in range(m):
        g = givens[i]
        if g:
            dom0.append(1 << (g - 1))
        else:
            dom0.append(full & (((1 << hi[i]) - 1) ^ ((1 << (lo[i] - 1)) - 1)))

    def qprop(dom, stack, dirty):
        peers_l = peers
        less_l = less
        greater_l = greater
        units_of_l = units_of
        while stack:
            c = stack.pop()
            dc = dom[c]
            if dc == 0:
                return False
            if dc & (dc - 1) == 0:
                for p in peers_l[c]:
                    dp = dom[p]
                    if dp & dc:
                        nd = dp & ~dc
                        if nd == 0:
                            return False
                        dom[p] = nd
                        stack.append(p)
                        dirty.update(units_of_l[p])
            for x in less_l[c]:
                dx = dom[x]
                ndc = dc & ((1 << (dx.bit_length() - 1)) - 1)
                if ndc == 0:
                    return False
                if ndc != dc:
                    dom[c] = ndc
                    dc = ndc
                    stack.append(c)
                    dirty.update(units_of_l[c])
                ndx = dx & (-1 << ((dc & -dc).bit_length()))
                if ndx == 0:
                    return False
                if ndx != dx:
                    dom[x] = ndx
                    stack.append(x)
                    dirty.update(units_of_l[x])
            for x in greater_l[c]:
                dx = dom[x]
                ndx = dx & ((1 << (dc.bit_length() - 1)) - 1)
                if ndx == 0:
                    return False
                if ndx != dx:
                    dom[x] = ndx
                    stack.append(x)
                    dirty.update(units_of_l[x])
                    dx = ndx
                ndc = dc & (-1 << ((dx & -dx).bit_length()))
                if ndc == 0:
                    return False
                if ndc != dc:
                    dom[c] = ndc
                    dc = ndc
                    stack.append(c)
                    dirty.update(units_of_l[c])
        return True

    def hscan(dom, stack, todo, dirty):
        assigned = False
        for ui in todo:
            unit = units[ui]
            cnt = [0] * (n + 1)
            last = [0] * (n + 1)
            for cell in unit:
                d = dom[cell]
                while d:
                    b = d & -d
                    d ^= b
                    v = b.bit_length()
                    cnt[v] += 1
                    last[v] = cell
            for v in range(1, n + 1):
                cv = cnt[v]
                if cv == 0:
                    return -1
                if cv == 1:
                    cell = last[v]
                    bit = 1 << (v - 1)
                    dc = dom[cell]
                    if dc != bit:
                        if dc & (dc - 1) == 0:
                            return -1
                        dom[cell] = bit
                        stack.append(cell)
                        dirty.update(units_of[cell])
                        assigned = True
        return 1 if assigned else 0

    def propagate(dom, stack, dirty):
        while True:
            if not qprop(dom, stack, dirty):
                return False
            if not dirty:
                return True
            todo = list(dirty)
            dirty.clear()
            if hscan(dom, stack, todo, dirty) < 0:
                return False
            if not stack and not dirty:
                return True

    def search(dom):
        best = -1
        bestkey = None
        bestmask = 0
        for i in range(m):
            d = dom[i]
            pc = d.bit_count()
            if pc > 1:
                key = (pc, -deg[i])
                if bestkey is None or key < bestkey:
                    bestkey = key
                    best = i
                    bestmask = d
        if best < 0:
            return dom
        bits = []
        mask = bestmask
        while mask:
            bit = mask & -mask
            mask ^= bit
            bits.append(bit)
        if len(bits) > 1:
            scored = []
            for bit in bits:
                s = 0.0
                for p in peers[best]:
                    dp = dom[p]
                    if dp & bit:
                        pc = dp.bit_count()
                        if pc > 1:
                            s += 1.0 / (pc - 1)
                v = bit.bit_length()
                for x in less[best]:
                    s += 2 * (dom[x] & ((1 << v) - 1)).bit_count()
                for x in greater[best]:
                    s += 2 * (dom[x] & (-1 << (v - 1))).bit_count()
                scored.append((s, bit))
            scored.sort(key=lambda t: t[0], reverse=True)
            bits = [b for _, b in scored]
        for bit in bits:
            nd = dom.copy()
            nd[best] = bit
            if propagate(nd, [best], set(units_of[best])):
                r = search(nd)
                if r is not None:
                    return r
        return None

    if not propagate(dom0, list(range(m)), set(range(2 * n))):
        return dom0
    r = search(dom0)
    return r if r is not None else dom0


def run_data(data):
    nums = list(map(int, data.split()))
    pos = 0
    t = nums[pos]
    pos += 1
    out = []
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
        sol = solve(n, givens, ineqs)
        for r in range(n):
            base = r * n
            out.append(" ".join(str(sol[base + c].bit_length()) for c in range(n)))
    return "\n".join(out) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = []
    try:
        names = sorted(x for x in os.listdir(in_dir) if x.endswith(".in"))
    except OSError:
        names = []
    if names:
        os.makedirs(out_dir, exist_ok=True)
        for name in names:
            with open(os.path.join(in_dir, name), "rb") as f:
                data = f.read()
            text = run_data(data)
            with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
                f.write(text)
    else:
        sys.stdout.write(run_data(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()

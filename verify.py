#!/usr/bin/env python3
"""Independent finite checks for the marked-product and stream constructions.

Only Python's standard library is needed. No file, network or proof text is read.
Finite type computations are exact at a specified coordinate and marker budget.
They are not a claim that this budget suffices in general.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, permutations, product

cache = lru_cache(maxsize=None)
if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


def words(letters, bound):
    for n in range(bound + 1):
        for seq in product(letters, repeat=n):
            yield ''.join(seq)


def mul(g, h):
    """Permutations act on the right."""
    return tuple(h[i] for i in g)


def inv(g):
    return tuple(g.index(i) for i in range(len(g)))


def image(w, eta):
    one = tuple(range(len(next(iter(eta.values())))))
    for x in w:
        one = mul(one, eta[x])
    return one


def cyclic(p, steps):
    return {x: tuple((i + step) % p for i in range(p)) for x, step in steps.items()}


def reachable(q, generators, step):
    reps = {q: ''}
    todo = deque([q])
    while todo:
        s = todo.popleft()
        for a in generators:
            t = step(s, a)
            if t not in reps:
                reps[t] = reps[s] + a
                todo.append(t)
    return reps


def orbit(unit, x, op):
    seen = set()
    y = unit
    while y not in seen:
        seen.add(y)
        y = op(y, x)
    return seen


def omega(x, op):
    # x^r, with r the first positive multiple of the eventual cycle
    # length after the preperiod. No choice of a numerical cutoff.
    seen = {}
    seq = []
    y = x
    while y not in seen:
        seen[y] = len(seq)
        seq.append(y)
        y = op(y, x)
    period = len(seq) - seen[y]
    r = len(seq) // period * period
    assert r > seen[y]
    e = seq[r - 1]
    assert op(e, e) == e
    return e


class Types:
    """Finite and infinite gap types, §2. At depth 0 None is a stream.
    Higher types are frozensets of (gap, letter, ..., gap) tuples.
    """
    def __init__(self, eta, h):
        self.eta = eta
        self.bounds = h
        self.id = image('', eta)

    def arity(self, n):
        return self.bounds if isinstance(self.bounds, int) else self.bounds[n-1]

    @cache
    def direct(self, n, w):
        if not n:
            return image(w, self.eta)
        answer = set()
        for m in range(min(len(w), self.arity(n)) + 1):
            for pos in combinations(range(len(w)), m):
                row, start = [], 0
                for i in pos:
                    row.extend((self.direct(n - 1, w[start:i]), w[i]))
                    start = i + 1
                answer.add(tuple(row + [self.direct(n - 1, w[start:])]))
        return frozenset(answer)

    @cache
    def join(self, n, x, y):
        if not n:
            return None if y is None else mul(x, y)
        h = self.arity(n)
        allowed = {m: [b for b in y if len(b) // 2 <= h - m]
                   for m in range(h + 1)}
        return frozenset(a[:-1] + (self.join(n - 1, a[-1], b[0]),) + b[1:]
                         for a in x for b in allowed[len(a) // 2])

    @staticmethod
    def below(x):
        z, = (t[0] for t in x if len(t) == 1)
        return z

    @cache
    def repeat(self, n, x):
        # Choose the first marked copy, its local tuple, then the tail.
        if not n:
            return None
        b = self.below(x)
        op = lambda s, t: self.join(n - 1, s, t)
        before = orbit(self.direct(n - 1, ''), b, op)
        rows = [{(self.repeat(n - 1, b),)}]
        for m in range(1, self.arity(n) + 1):
            out = set()
            for t in x:
                j = len(t) // 2
                if 0 < j <= m:
                    for first, tail in product(before, rows[m - j]):
                        out.add((op(first, t[0]),) + t[1:-1] +
                                (op(t[-1], tail[0]),) + tail[1:])
            rows.append(out)
        return frozenset().union(*rows)

    def stream(self, n, stem, period):
        assert period
        return self.join(n, self.direct(n, stem),
                         self.repeat(n, self.direct(n, period)))

    @cache
    def literal_lasso(self, n, stem, period):
        """Independent position enumeration. A first marker can be placed
        once for each (suffix phase, type of skipped prefix). Future choices
        repeat once this pair repeats. Prefix types are computed literally.
        """
        assert period
        if not n:
            return None
        out = set()
        for m in range(self.arity(n) + 1):
            out.update(self.first(n, m, stem, period))
        return frozenset(out)

    @cache
    def first(self, n, m, stem, period):
        if m == 0:
            return frozenset({(self.literal_lasso(n - 1, stem, period),)})
        seen, choices = set(), set()
        gap = ''
        while True:
            g = self.direct(n - 1, gap)
            state = (g, stem, period)
            if state in seen:
                return frozenset(choices)
            seen.add(state)
            if stem:
                a, stem = stem[0], stem[1:]
            else:
                a, period = period[0], period[1:] + period[0]
            for rest in self.first(n, m - 1, stem, period):
                choices.add((g, a) + rest)
            gap += a

    def threshold(self, n):
        t = 0
        for i in range(1, n+1):
            h = self.arity(i)
            t = h + (h + 1) * t
        return t

    def finite_monoid(self, n):
        return reachable(self.direct(n, ''), self.eta,
                         lambda q, a: self.join(n, q, self.direct(n, a)))


def clear_types():
    for f in (Types.direct, Types.join, Types.repeat, Types.literal_lasso, Types.first):
        f.cache_clear()


def test_types():
    c2 = cyclic(2, {'a': 1, 'b': 1})
    s3 = {'a': (1, 0, 2), 'b': (1, 2, 0)}
    assert image('ab', s3) != image('ba', s3)
    finite = lassos = powers = 0
    for eta, h, depth in [(c2, 2, 2), (s3, 2, 2), (c2, 1, 3),
                          (cyclic(1, {'a': 0, 'b': 0}), 1, 4)]:
        ty = Types(eta, h)
        for n in range(1, depth + 1):
            for w in words('ab', 5):
                for i in range(len(w) + 1):
                    assert ty.direct(n, w) == ty.join(n, ty.direct(n, w[:i]),
                                                      ty.direct(n, w[i:]))
                    finite += 1
            for v in words('ab', 3 if n < 3 else 2):
                if not v:
                    continue
                for u in words('ab', 2):
                    z = ty.stream(n, u, v)
                    assert z == ty.literal_lasso(n, u, v)
                    for i in range(len(v)):
                        assert z == ty.stream(n, u + v[:i], v[i:] + v[:i])
                    assert z == ty.stream(n, u + v, v * 2)
                    lassos += 1
                if image(v, eta) == ty.id:
                    # Repeated squaring uses type multiplication, not long
                    # literal position lists. The threshold is from (7).
                    x = ty.direct(n, v)
                    y = ty.direct(n, '')
                    for _ in range(ty.threshold(n)):
                        y = ty.join(n, y, x)
                    assert ty.join(n, y, x) == y
                    powers += 1
        clear_types()
    assert powers and lassos and finite
    print("gap types:", finite, "finite cuts,", lassos, "lassos,", powers, "neutral powers")


def test_finite_algebras():
    insertions = normalized = nonunique = prefix = 0
    for p, n, h, alphabet in [(2, 1, 1, 'ab'), (3, 1, 2, 'a'), (2, 2, 1, 'a'),
                              (1, 2, 1, 'ab'), (2, 3, 1, 'a')]:
        ty = Types(cyclic(p, {a: 1 for a in alphabet}), h)
        reps = ty.finite_monoid(n)
        op = lambda u, v: ty.join(n, u, v)
        es = {x: omega(x, op) for x in reps}
        for x, w in reps.items():
            assert x == ty.direct(n, w)
            for v in reps:
                a, b = ty.below(v), ty.below(x)
                if (a == b if n == 1 else a <= b):
                    e = es[x]
                    assert op(e, x) <= op(op(e, v), e)
                    insertions += 1
        pairs = {}
        for a, b in product(reps, repeat=2):
            x, e = op(a, b), op(b, a)
            if op(x, a) == a and op(e, b) == b:
                pairs.setdefault((x, e), []).append((a, b))
        for witnesses in pairs.values():
            nonunique += len(witnesses) > 1
            for (a, b), (c, d) in product(witnesses, repeat=2):
                if a <= c and b <= d:
                    assert (a, b) == (c, d)
                    normalized += 1
        idem = set(es.values())
        for e, q in product(idem, repeat=2):
            if op(op(e, q), e) == q:
                for c in reps:
                    if op(q, c) == e:
                        assert q == e and op(e, c) == e
                        prefix += 1
        clear_types()
    assert nonunique > 0
    ty = Types(cyclic(2, {'a': 1}), 1)
    x = ty.direct(1, 'a')
    op = lambda u, v: ty.join(1, u, v)
    e = omega(x, op)
    assert op(e, x) != e  # The unrestricted absorption inference is false.
    assert ty.direct(1, '') <= ty.direct(1, 'aa')
    assert not ty.direct(1, '') <= x
    assert ty.direct(2, 'a') != ty.direct(2, '')
    assert op(x, ty.direct(1, '')) == op(ty.direct(1, ''), x)
    print("finite monoids:", insertions, "insertions,", normalized, "ordered pairs,",
          nonunique, "nonunique fibers,", prefix, "prefix squeezes")



def closure(starts, arcs):
    out = set(starts)
    frontier = list(out)
    while frontier:
        q = frontier.pop()
        for t in arcs.get(q, ()):
            if t not in out:
                out.add(t)
                frontier.append(t)
    return out


class Buchi:
    def __init__(self, size, graph, finals):
        self.states = range(size)
        self.graph = graph
        self.finals = frozenset(finals)
        self.empty = frozenset((q, 0, q) for q in self.states)
        self.letters = {a: frozenset((q, int(r in self.finals), r) for q, r in g)
                        for a, g in graph.items()}

    @staticmethod
    def compose(x, y):
        return frozenset((p, f | g, r) for p, f, q in x for t, g, r in y if t == q)

    @staticmethod
    def act(x, v):
        return frozenset(p for p, _, q in x if q in v)

    def inf(self, block):
        adj = {p: {r for q, _, r in block if p == q} for p in self.states}
        reach = {p: closure([p], adj) for p in self.states}
        cofinal = {p for p, f, q in block if f and p in reach[q]}
        return frozenset(p for p in self.states if reach[p] & cofinal)

    def lasso_graph(self, stem, period):
        """Büchi test on the position graph, without using block labels."""
        word = stem + period
        assert period
        arcs = {}
        for i, a in enumerate(word):
            j = i + 1 if i + 1 < len(word) else len(stem)
            for p, q in self.graph[a]:
                arcs.setdefault((i, p), set()).add((j, q))
        targets = {v for v in arcs if v[1] in self.finals and
                   v in closure(arcs[v], arcs)}
        return frozenset(q for q in self.states if closure([(0, q)], arcs) & targets)


def test_linked():
    count = rejecting = ambiguous = 0
    edges = list(product(range(2), repeat=2))
    graphs = [set(c) for n in range(5) for c in combinations(edges, n)]
    for a, b in product(graphs, repeat=2):
        aut = Buchi(2, {'a': a, 'b': b}, {1})
        op = aut.compose
        reps = reachable((False, aut.empty), 'ab',
                         lambda x, l: (True, op(x[1], aut.letters[l])))
        for (nonempty, e), v in reps.items():
            if not nonempty or op(e, e) != e:
                continue
            tail = aut.inf(e)
            for (used, s), u in reps.items():
                if used and op(s, e) == s:
                    ans = aut.act(s, tail)
                    assert ans == aut.lasso_graph(u, v)
                    count += 1
                    rejecting += 0 not in ans
                    ambiguous += any((x, 1 - bit, y) in s for x, bit, y in s)
    assert 0 < rejecting < count and ambiguous
    print("Büchi:", len(graphs)**2, "automata,", count, "linked pairs,",
          ambiguous, "with both visit bits")


def truth_space(aut, ty, n):
    """Compute V for a full finite family by enumerating ALL joint linked pairs.
    The finite family is given by theta, depth n, and marker bound h per node.
    """
    op = lambda r, s: (r[0] or s[0], aut.compose(r[1], s[1]),
                       ty.join(n, r[2], s[2]))
    letters = {a: (True, aut.letters[a], ty.direct(n, a)) for a in aut.letters}
    reps = reachable((False, aut.empty, ty.direct(n, '')), letters,
                     lambda r, a: op(r, letters[a]))
    out = set()
    for e, v in reps.items():
        if not e[0] or op(e, e) != e:
            continue
        vec = aut.inf(e[1])
        inf_type = ty.repeat(n, e[2])
        for s, u in reps.items():
            if op(s, e) == s:
                label = aut.act(s[1], vec)
                sig = ty.join(n, s[2], inf_type)
                assert label == aut.lasso_graph(u, v)
                assert sig == ty.literal_lasso(n, u, v)
                out.add((label, sig))
    return out


def cover(vectors, source, obstacles, boolean):
    """Return the cones (or complete cells), or None on a common star."""
    cones = set()
    for label, t in vectors:
        if not source(label):
            continue
        cone = {b for b, s in vectors if (s == t if boolean else s >= t)}
        if all(any(bad(b) for b in cone) for bad in obstacles):
            return None
        cones.add(t)
    return cones


def test_covering():
    # A deterministic safety automaton for the single alternating stream.
    aut = Buchi(3, {'a': {(0, 1), (1, 2), (2, 2)},
                    'b': {(0, 2), (1, 0), (2, 2)}}, {0, 1})
    yes, no = lambda b: 0 in b, lambda b: 0 not in b
    spaces = []
    for p in (1, 2, 3):
        ty = Types(cyclic(p, {'a': 1, 'b': 1}), 1)
        v = truth_space(aut, ty, 1)
        assert bool(cover(v, yes, [no], True)) == (p == 2)
        assert bool(cover(v, no, [yes], False)) == (p == 2)
        assert cover(v, yes, [no], False) is None
        assert cover(v, yes, [], True) is None
        assert cover(v, lambda b: False, [], True) == set()
        spaces.append(len(v))
        clear_types()
    # Each initial state accepts streams with only its own letter.
    aut = Buchi(2, {'a': {(0, 0)}, 'b': {(1, 1)}}, {0, 1})
    ty = Types(cyclic(1, {'a': 0, 'b': 0}), 1)
    v = truth_space(aut, ty, 1)
    all_words = lambda b: True
    a, b = lambda tag: 0 in tag, lambda tag: 1 in tag
    for mode in (True, False):
        assert cover(v, all_words, [a], mode) is None
        assert cover(v, all_words, [b], mode) is None
        assert cover(v, all_words, [a, b], mode)
    # Level two, first position: word starts with a. The leading gap is empty.
    first = Buchi(2, {'a': {(0, 1), (1, 1)}, 'b': {(1, 1)}}, {1})
    v2 = truth_space(first, ty, 2)
    assert cover(v2, yes, [no], False)
    assert cover(v2, no, [yes], False)
    print("all linked truth cells: alternating singleton at moduli 1,2,3 =", spaces,
          "and first-letter test at level 2 =", len(v2))
    clear_types()


def test_phase_failure():
    # Same erased word, different slot choices. Both pieces of a neutral
    # product can be nonneutral, including for noncommuting generators.
    eta = {'a': (1, 0, 2), 'b': (1, 2, 0)}
    ty = Types(eta, 1)
    one = ty.id
    captured = crossing = 0
    for w in words('ab', 6):
        if image(w, eta) != one:
            continue
        low = ty.direct(1, w)
        pairs = set()
        for i in range(len(w) + 1):
            a, b = w[:i], w[i:]
            x, y = image(a, eta), image(b, eta)
            assert y == inv(x)
            assert low == ty.join(1, ty.direct(1, a), ty.direct(1, b))
            pairs.add((ty.direct(2, a), ty.direct(2, b)))
            captured += x != one
        crossing += len(pairs) > 1
    assert captured and crossing
    # At a level-one letter preimage, a middle letter must be allowed to
    # switch slots. With fixed tagging, the target (empty,a) is impossible.
    left, right = ('a', ''), ('', 'a')
    assert ty.direct(1, ''.join(left)) == ty.direct(1, ''.join(right))
    assert any(ty.direct(2, x) != ty.direct(2, y) for x, y in zip(left, right))
    # For a fresh # the neutral sentinel test depends on the chosen
    # coordinate, even when the same source and tail are used.
    for p in (2, 3, 5):
        tests = Types(cyclic(p, {'a': 1, '#': 0}), 2)
        start = tests.stream(1, '', '#')
        for k in range(2 * p + 1):
            assert (start <= tests.stream(1, 'a' * k, '#')) == (k % p == 0)
    print("slot/phase:", captured, "neutral products with nonneutral factors,",
          crossing, "unequal slot families")
    clear_types()



def annotated(word, eta):
    g = image('', eta)
    ans = []
    for c in word:
        ans.append((g, c))
        g = mul(g, eta[c])
    return ans, g


def scattered_prefix(seq, h):
    ans = {()}
    for c in seq:
        ans.update({w + (c,) for w in ans if len(w) < h})
    return frozenset(ans)


def test_extension():
    # All connected two-vertex partial-injection systems on a,b.
    # Try every pair of maps into S3 and two assignments of the reverse
    # symbols. The second assignment is independent of the inverse law.
    maps = [dict()]
    for r in (1, 2):
        for dom in combinations(range(2), r):
            for ran in permutations(range(2), r):
                maps.append(dict(zip(dom, ran)))
    s3 = list(permutations(range(3)))
    one = s3[0]
    good = bad = unfaithful = 0
    for a, b in product(maps, repeat=2):
        if all(i == j for m in (a, b) for i, j in m.items()):
            continue
        act = {'a': a, 'b': b, 'A': {y: x for x, y in a.items()},
               'B': {y: x for x, y in b.items()}}
        def walk(w):
            q = 0
            for c in w:
                if q is None:
                    return None
                q = act[c].get(q)
            return q
        for x, y in product(s3, repeat=2):
            for r, l in ((inv(x), inv(y)), (s3[1], s3[-1])):
                eta = dict(a=x, b=y, A=r, B=l)
                paths = {(0, one): ''}
                todo = deque(paths)
                while todo:
                    v, g = todo.popleft()
                    for c in act:
                        if v not in act[c]:
                            continue
                        nxt = (act[c][v], mul(g, eta[c]))
                        if nxt not in paths:
                            paths[nxt] = paths[(v, g)] + c
                            todo.append(nxt)
                cosets = [{g for v, g in paths if v == i} for i in range(2)]
                loops, other = cosets
                assert other and one in loops
                for orb in cosets:
                    assert {mul(j, next(iter(orb))) for j in loops} == orb
                if loops.isdisjoint(other):
                    for c in 'ab':
                        for i, j in act[c].items():
                            assert {mul(g, eta[c]) for g in cosets[i]} == cosets[j]
                    good += 1
                    continue
                assert other == loops
                # Pick u ending away from 0 at image 1, v=z=t=empty.
                u = paths[(1, one)]
                assert walk(u) == 1
                blocks = []
                universe = set()
                for (q, g), w in paths.items():
                    for c, step in act.items():
                        if q not in step:
                            continue
                        universe.add((g, c))
                        v = w + c
                        back = v.swapcase()[::-1]
                        loop = v + back
                        correction = paths[(0, inv(image(loop, eta)))]
                        blocks.append(loop + correction)
                s = ''.join(blocks)
                assert walk(s) == 0 and image(s, eta) == one
                assert set(annotated(s, eta)[0]) == universe
                # Both streams continue with # forever at the same phase.
                # The bad word fails the first #, defined only at state 0.
                left, right = s * 3, s * 3 + u
                assert walk(left) == 0 and walk(right) == 1
                eta['#'] = s3[3]
                tail = '#' * 6  # two full 3-cycles, enough for two marks
                seq1, g1 = annotated(left + tail, eta)
                seq2, g2 = annotated(right + tail, eta)
                assert g1 == g2
                # Dynamic update only at the final suffix. Every length <=2
                # tuple of loop annotations is present already after two s's.
                assert set(annotated(u, eta)[0]) <= universe
                if bad % 43 == 0:
                    assert scattered_prefix(seq1, 2) == scattered_prefix(seq2, 2)
                unfaithful += r != inv(x) or l != inv(y)
                bad += 1
    assert min(good, bad, unfaithful) > 0
    print("coset maps:", good, "embeddings,", bad, "collision witnesses,",
          unfaithful, "collisions with independent reverse assignments")


def prime_after(n):
    x = n + 1
    while any(x % d == 0 for d in range(2, int(x**0.5) + 1)):
        x += 1
    return x


def test_diagonal():
    # A finite run with late issuance and simultaneous new discoveries.
    discovery = {0: 3, 2: 3, 5: 6, 4: 10, 12: 12}
    ks, primes = [], {}
    for s in range(18):
        k = ks[-1] + 1 if ks else 1
        while any((k - ks[i]) % p == 0 for i, p in primes.items()):
            k += 1
        ks.append(k)
        for i in discovery:
            if discovery[i] == s:
                primes[i] = prime_after(max([s, k, 2] + list(primes.values())))
    controls = 0
    for i, p in primes.items():
        eta = cyclic(p, {'a': 1, 'b': -ks[i]})
        for e, k in enumerate(ks):
            u = 'a' * k + 'b'
            phase = image(u, eta)
            if i == e:
                assert phase == image('', eta)
                assert [g[0] for g, _ in annotated(u, eta)[0]] == list(range(k + 1))
            else:
                assert {g[0] for g in orbit(image('', eta), phase, mul)} == set(range(p))
                seq, end = annotated(u * p, eta)
                assert { (g[0], x) for g, x in seq } == set(product(range(p), 'ab'))
                assert end == image('', eta)
            controls += 1
    # On each finite subproduct the period generates all factors at once
    # for an index still unissued. Compare concrete simultaneous residues.
    from math import gcd
    for e in set(range(len(ks))) - primes.keys():
        for i, j in combinations(primes, 2):
            p, q = primes[i], primes[j]
            pairs = {((ks[e] - ks[i]) * t % p, (ks[e] - ks[j]) * t % q)
                     for t in range(p * q)}
            assert gcd(p, q) == 1 and len(pairs) == p * q
            controls += 1
    print("prime issuance:", controls, "single and joint coordinate checks")



def test_joint_exits(bounds):
    # Build the single source in (17) INSIDE the finite type monoid.
    # Level 1 sees the same neutral class on every designated outside
    # product. Its factors are individually odd. A second pass with two
    # markers at the lowest level sees a non-idempotent neutral class.
    ty = Types(cyclic(2, {'a': 1, 'b': 1}), bounds)
    k = 3
    op = lambda x, y: ty.join(k, x, y)
    typ = lambda w: ty.direct(k, w)
    def concat(*args):
        result = typ('')
        for x in args:
            result = op(result, x)
        return result
    def proj(x, level):
        for _ in range(k - level):
            x = ty.below(x)
        return x
    a = 'abba'
    e = ty.direct(1, a)
    assert (e != ty.join(1, e, e)) == (bounds[0] == 2)
    E = omega(e, lambda x, y: ty.join(1, x, y))
    assert ty.join(1, e, E) == E == ty.join(1, E, e)
    blocks, marks = [], []
    for i, w in enumerate(('abba', 'baab', 'aabb', 'bbaa')):
        b, A = typ(a[:1]), typ(a[1:])
        t3, r = typ(a[:3]), typ(a[3:])
        assert all(proj(x, 0) != ty.id for x in (b, A, t3, r))
        assert proj(op(b, A), 1) == proj(op(t3, r), 1) == e
        child = omega(typ(w), op)
        assert proj(child, 1) == E
        # At even-numbered exits use an insertion at level 2.
        middle = child
        if i % 2:
            center = typ(a)
            assert proj(center, 1) <= proj(child, 1)
            middle = concat(child, center, child)
            assert proj(child, 2) <= proj(middle, 2)
            if bounds[1] == 2:
                assert proj(child, 2) < proj(middle, 2)
        block = concat(b, A, middle, t3, r)
        assert proj(block, 1) == E
        blocks.append(block)
        marks.append((child, b, A, middle, t3, r))
    F = concat(*blocks)
    V = omega(F, op)
    source = ty.repeat(k, V)
    assert ty.repeat(k, F) == source
    targets = set()
    for i, (w, b, A, middle, t3, r) in enumerate(marks):
        J, rest = concat(*blocks[:i]), concat(*blocks[i+1:])
        zp = op(concat(t3, r, rest), source)
        tail = ty.repeat(k, w)
        assert proj(zp, 1) == proj(tail, 1)
        assert proj(tail, 2) <= proj(op(middle, zp), 2)
        residual = op(concat(J, b, A), tail)
        assert proj(residual, 2) <= proj(source, 2)
        target = op(V, residual)
        assert source <= target
        targets.add(target)
    if bounds[1] == 2:
        assert len(targets) == 4 and source not in targets
    print("joint exits at", bounds, ":", len(blocks), "blocks,", len(targets),
          "target type(s) above one level-3 source")
    clear_types()



def tiny_grid(monoid, width, labels):
    """Build all downsets of all templates of total width at most two.
    Root colors here have one fixed grade. -1 is an invalid tagged product.
    """
    assert 1 <= width <= 2
    marks = range(1, 1 << labels)
    trees = [(m,) for m in marks]
    if width == 2:
        trees += list(product(marks, repeat=2))
    ids = {t: i for i, t in enumerate(trees)}

    def weak(x, y):
        # For lengths 1,2 the shape is always a chain. Either stutter
        # at one target vertex, or use its strict edge.
        return any(all((a & b) == a for a in x) for b in y) or (
            len(x) == len(y) == 2 and all((a & b) == a for a, b in zip(x, y)))

    down = [sum(1 << i for i, x in enumerate(trees) if weak(x, y)) for y in trees]
    sets = sorted({0})
    for d in down:
        sets = sorted(set(sets) | {s | d for s in sets})
    index = {s: i for i, s in enumerate(sets)}
    cover = [[t for i, t in enumerate(trees) if (s >> i) & 1] for s in sets]
    times = {}
    for x, y in product(marks, repeat=2):
        times[x, y] = sum(1 << z for z in
                          {monoid[a][b] for a in range(labels) if (x >> a) & 1
                           for b in range(labels) if (y >> b) & 1} if z >= 0)
    pair = {}
    for x, y in product(trees, repeat=2):
        if len(x) == len(y):
            t = tuple(times[a, b] for a, b in zip(x, y))
            pair[x, y] = down[ids[t]] if all(t) else 0
        else:
            pair[x, y] = 0
    def multiply(left, right):
        val = 0
        for x in left:
            for y in right:
                val |= pair[x, y]
        return index[val]
    mult = [[multiply(a, b) for b in cover] for a in cover]
    m = len(sets)
    unit = index[down[ids[(1,)]]]
    for a in range(m):
        assert mult[a][unit] == a == mult[unit][a]
        for b in range(m):
            # Compare whole rows for all third factors.
            assert mult[mult[a][b]] == [mult[a][bc] for bc in mult[b]]
    ideals = [{mult[xa][b] for xa in (row[a] for row in mult) for b in range(m)}
              for a in range(m)]
    corrections = 0
    idem = [a for a in range(m) if mult[a][a] == a]
    for e, p in product(idem, repeat=2):
        if sets[e] & ~sets[p]:
            continue
        g = mult[mult[e][p]][e]
        assert not (sets[e] & ~sets[g]) and mult[g][g] == g
        if g != e:
            assert ideals[g] < ideals[e]
            corrections += 1
    return sets, mult, corrections


def test_grids():
    c2 = ((0, 1), (1, 0))
    # Empty support, first slot, second slot, both. Monotone tags only.
    tagged = ((0, 1, 2, 3), (1, 1, 3, 3), (2, -1, 2, -1), (3, -1, 3, -1))
    small, sm, s = tiny_grid(c2, 1, 2)
    big, bm, b = tiny_grid(c2, 2, 2)
    slots, tm, t = tiny_grid(tagged, 1, 4)
    restriction = [small.index(x & 7) for x in big]
    assert len(big) > len(small) and set(restriction) == set(range(len(small)))
    for i, j in product(range(len(big)), repeat=2):
        assert restriction[bm[i][j]] == sm[restriction[i]][restriction[j]]
    # Product of the principal one-vertex sets for opposite slots is
    # illegal in just one direction. A missing validity check fails here.
    left = slots.index(1 << 1)
    right = slots.index(1 << 3)
    assert slots[tm[left][right]] and not slots[tm[right][left]]
    assert t > 0
    print("template monoids:", [len(small), len(big), len(slots)],
          "elements,", s + b + t, "strict ideal corrections")


def test_paths_and_cover():
    # Two disjoint 2-chains with both directions at the level of labels.
    edges = [(0, 1), (2, 3)]
    le = {(q, q) for q in range(4)} | set(edges)
    labels = 'abba'
    def realizes(seq):
        options = set(range(4))
        for a in seq:
            options = {y for x, y in le if x in options and labels[y] == a}
        return bool(options)
    assert realizes('ab') and realizes('ba') and not realizes('aba')
    # For every nonempty subset of {two labels} x {three bits}, use a
    # repeated path to recover a common Boolean cell. Instead of sampling
    # subsets, enumerate every ordered pair of nonempty truth-vector sets.
    bitsets = [set(i for i in range(8) if (k >> i) & 1) for k in range(1, 256)]
    up = [{t for t in range(8) if (t | s) == t} for s in range(8)]
    def advance(prev, target):
        return set().union(*(up[s] for s in prev)) & target
    failures = 0
    for a, b in product(bitsets, repeat=2):
        current = {0}
        for _ in range(4):
            current = advance(advance(current, a), b)
        assert bool(current) == bool(a & b)
        failures += not current
    assert failures > 0
    print("Boolean paths:", len(bitsets)**2, "two-label systems,", failures, "separated")


def linear_test(gens, eta):
    """J_pi over Z. Uppercase letters denote formal inverses here."""
    rank = len(eta)
    one = image('', eta)
    group = list(reachable(one, eta, lambda x, a: mul(x, eta[a])))
    col = {(a, d): i for i, (a, d) in enumerate(product(eta, group))}
    rows = []
    for w in gens:
        for d in group:
            row = [0] * (len(group) * rank)
            pos = d
            for c in w:
                a = c.lower()
                if c.isupper():
                    pos = mul(pos, inv(eta[a]))
                    row[col[a, pos]] -= 1
                else:
                    row[col[a, pos]] += 1
                    pos = mul(pos, eta[a])
            rows.append(row)
    return rows, group


def determinant(a):
    if not a:
        return 1
    assert len(a[0]) == len(a)
    return sum((-1)**j * x * determinant([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def test_linear_obstruction():
    eta = cyclic(2, {'a': 1, 'b': 0})
    trivial = cyclic(1, {'a': 0, 'b': 0})
    gens = ('a', 'bbaB')
    assert determinant(linear_test(gens, trivial)[0]) == 1
    matrix, _ = linear_test(gens, eta)
    assert determinant(matrix) == 3
    # Generate the actual affine permutations and the image of H.
    # Composition here is left action, opposite to mul on row states.
    x = {'a': (0, 2, 1), 'b': (1, 2, 0)}
    x['B'] = inv(x['b'])
    full = reachable(tuple(range(3)), 'ab', lambda g, a: mul(g, x[a]))
    sub = reachable(tuple(range(3)), gens, lambda g, w: mul(g, image(w[::-1], x)))
    assert (len(full), len(sub)) == (6, 2) and all(g[0] == 0 for g in sub)

    # Matrix evaluation versus composition on every input vector over F3,
    # for signed words and three different binary assignments to C2.
    count = 0
    ws = tuple(words('abAB', 3))
    for ea, eb in ((1, 0), (0, 1), (1, 1)):
        eta = cyclic(2, {'a': ea, 'b': eb})
        matrix, group = linear_test(ws, eta)
        for vec in product(range(3), repeat=4):
            tr = dict(a=vec[:2], b=vec[2:])
            def action(w):
                z = [0, 0]
                for c in reversed(w):
                    a = c.lower()
                    perm = [group.index(mul(d, eta[a])) for d in group]
                    if c.islower():
                        z = [(tr[a][i] + z[perm[i]]) % 3 for i in range(2)]
                    else:
                        z = [(z[j] - tr[a][j]) % 3 for j in inv(perm)]
                return z
            values = [sum(a*b for a, b in zip(row, vec)) % 3 for row in matrix]
            assert values == [u for w in ws for u in action(w)]
            count += len(ws)
    # Noncommuting linear actions check sidedness in the regular module.
    eta = {'a': (1, 0, 2), 'b': (1, 2, 0)}
    matrix, group = linear_test(ws, eta)
    assert len(group) == 6
    for i in range(12):
        tr = {a: [int(6*k+d == i) for d in range(6)] for k, a in enumerate(eta)}
        answer = []
        for w in ws:
            z = [0] * 6
            for c in reversed(w):
                a = c.lower()
                perm = [group.index(mul(d, eta[a])) for d in group]
                if c.islower():
                    z = [tr[a][j] + z[perm[j]] for j in range(6)]
                else:
                    z = [z[j] - tr[a][j] for j in inv(perm)]
            answer.extend(z)
        assert answer == [row[i] for row in matrix]
        count += len(ws)
    print("integer obstruction:", count, "affine word evaluations, determinants 1 and 3")


def cancels(specs):
    """Free reduction to identity on a concatenation of inverse graphs."""
    arcs = []
    empty = {(x, x) for x in range(2 * len(specs))}
    for i, (edges, start, end) in enumerate(specs):
        if i:
            empty.add((2 * (i-1) + specs[i-1][2], 2 * i + start))
        for a, x, y in edges:
            arcs.extend(((2*i+x, a, 2*i+y), (2*i+y, a.swapcase(), 2*i+x)))
    while True:
        new = {(a, d) for a, b in empty for c, d in empty if c == b}
        new |= {(a, d) for a, x, b in arcs for c, y, d in arcs
                if x.swapcase() == y and (b, c) in empty}
        if new <= empty:
            return (specs[0][1], 2*(len(specs)-1) + specs[-1][2]) in empty
        empty |= new


def parity_images(spec, p):
    # Each letter swaps the two vertices of C2. For a backward traversal
    # the counter of the corresponding *forward* edge receives -1.
    edges, start, end = spec
    adj = {0: [], 1: []}
    for a, x, y in edges:
        adj[x].append((a, y))
        adj[y].append((a.upper(), x))
    init = (start, (0, 0, 0, 0))
    seen, todo = {init}, [init]
    while todo:
        v, counts = todo.pop()
        for a, w in adj[v]:
            diff = list(counts)
            sign = 1 if a.islower() else -1
            source = v if sign == 1 else w
            pos = 2 * (start ^ source) + int(a.lower() == 'b')
            diff[pos] = (diff[pos] + sign) % p
            nxt = (w, tuple(diff))
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return {v for x, v in seen if x == end}


def test_path_products():
    edges = [(a, v, 1-v) for a in 'ab' for v in (0, 1)]
    specs = [(es, x, y) for size in range(5) for es in combinations(edges, size)
             for x, y in product((0, 1), repeat=2)]
    truth = {(a, b): cancels([a, b]) for a, b in product(specs, repeat=2)}
    recovered = 0
    for p in (2, 3):
        values = {s: parity_images(s, p) for s in specs}
        for a, b in truth:
            h = a[1] ^ a[2]
            coarse = bool(values[a] and values[b] and h == (b[1] ^ b[2]))
            # To compare counters in the two blocks the first block's
            # displacement must translate the second block's edge names.
            fine = coarse and any(tuple(-c[j ^ (2*h)] % p for j in range(4))
                                  in values[b] for c in values[a])
            assert fine == truth[a, b]
            recovered += coarse and not fine
    assert recovered
    # For three or more segments a balanced closed walk always admits
    # one of the cuts of the induction. Use a directed triangle with
    # distinct edges for the two generators and their reverses.
    cuts = 0
    for w in words('abAB', 5):
        if len(w) < 3:
            continue
        v, lamp, nodes = 0, {}, [0]
        for c in w:
            step = 1 if c.islower() else -1
            t = (v + step) % 3
            key = (v if step == 1 else t, c.lower())
            lamp[key] = lamp.get(key, 0) + step
            v = t
            nodes.append(v)
        if v or any(x % 2 for x in lamp.values()):
            continue
        for k in (3, 4, 5):
            for boundaries in combinations(range(len(w)+1), k-1):
                b = (0,) + boundaries + (len(w),)
                traces = [set(nodes[b[i]:b[i+1]+1]) for i in range(k)]
                triple = any(x & y & z for x, y, z in combinations(traces, 3))
                chord = any(traces[i] & traces[j] for i, j in combinations(range(k), 2)
                            if 1 < j - i < k-1)
                assert triple or chord
                cuts += 1
    assert cuts
    print("path products:", len(truth)*2, "image vs cancellation tests,",
          recovered, "coarse errors eliminated,", cuts, "cyclic cuts")


def test_binary_programs():
    partial = [dict()]
    for k in (1, 2):
        partial += [dict(zip(d, r)) for d in combinations(range(2), k)
                    for r in permutations(range(2), k)]
    checks = 0
    for a, b in product(partial, repeat=2):
        instructions = [a, b, {v: k for k, v in a.items()},
                        {v: k for k, v in b.items()}, {0: 0}]
        m = len(instructions)
        x = {(v, i): (v, (i+1) % m) for v in range(2) for i in range(m)}
        y = {(v, i): (u, i) for i, t in enumerate(instructions) for v, u in t.items()}
        def run(point, word):
            for c in word:
                point = (x if c == 'x' else y).get(point)
                if point is None:
                    break
            return point
        codes = ['x' * j + 'y' + 'x' * (m-j) for j in range(m)]
        for i, j in product(range(m), repeat=2):
            for v in range(2):
                t = instructions[j].get(instructions[i].get(v))
                assert run((v, 0), codes[i]+codes[j]) == (None if t is None else (t, 0))
                checks += 1
        assert run((0, 0), codes[-1]) == (0, 0)
        assert run((1, 0), codes[-1]) is None
    print("binary programs:", checks, "composed instructions")


def test_laurent_refinements():
    """Right multiplication on F(a,b)/[K,K] K^4, K = ker(a->1,b->0 mod 2).
    A tree transversal is 1,a. The free loops are a^2, b, aba^-1.
    Compare the character matrix to the lifted signed-path calculation.
    """
    states = list(product(range(2), range(4), range(4), range(4)))
    idx = {s: j for j, s in enumerate(states)}
    a = tuple(idx[1-q, (x+q) % 4, y, z] for q, x, y, z in states)
    b = tuple(idx[q, x, (y+1-q) % 4, (z+q) % 4] for q, x, y, z in states)
    perms = {'a': a, 'b': b, 'A': inv(a), 'B': inv(b)}
    assert len(reachable(0, 'ab', lambda q, c: perms[c][q])) == len(states)
    assert len(reachable(tuple(range(128)), 'ab',
                         lambda g, c: mul(g, perms[c]))) == len(states)
    checks = 0
    for X, Y, Z in product(range(1, 5), repeat=3):
        char = [pow(X, x, 5)*pow(Y, y, 5)*pow(Z, z, 5) % 5 for q, x, y, z in states]
        # Row q -> column q', monomial multiplier evaluated in F5.
        steps = {'a': ((1, 1), (0, X)), 'b': ((0, Y), (1, Z)),
                 'A': ((1, pow(X, 3, 5)), (0, 1)),
                 'B': ((0, pow(Y, 3, 5)), (1, pow(Z, 3, 5)))}
        for w in words('abAB', 3):
            # Each pair of columns holds the coefficients on the two
            # starting layers of a generator. Compare all four at once.
            eval_rows = []
            for layer in (0, 1):
                q, coeff, row = layer, 1, [0] * 4
                for c in w:
                    col = 0 if c.lower() == 'a' else 2
                    if c.islower():
                        row[col+q] += coeff
                    q, factor = steps[c][q]
                    coeff = coeff * factor % 5
                    if c.isupper():
                        row[col+q] -= coeff
                eval_rows.append(row)
            for start in (0, 4, 17, 32, 51, 64, 70, 92, 103, 127):
                pos, row = start, [0] * 4
                for c in w:
                    tail = perms[c][pos] if c.isupper() else pos
                    row[(0 if c.lower() == 'a' else 2) + states[tail][0]] += (
                        -char[tail] if c.isupper() else char[tail])
                    pos = perms[c][pos]
                ref = eval_rows[states[start][0]]
                assert all((u - char[start]*v) % 5 == 0 for u, v in zip(row, ref))
                checks += 1
    print("Laurent refinements:", checks, "lifted rows over 64 characters")


def test_derived_depth():
    # In every metabelian group c is trivial. On four points it can
    # cancel the displacement of b without changing its quotient in S3.
    perm = {'a': (1, 0, 2, 3), 'b': (1, 2, 3, 0)}
    perm.update({g.upper(): inv(h) for g, h in list(perm.items())})
    def comm(u, v):
        return u + v + u[::-1].swapcase() + v[::-1].swapcase()
    c = comm(comm('a', 'b'), comm('a', 'B'))
    h = ['a', c + 'b']
    full = reachable(tuple(range(4)), 'ab', lambda g, a: mul(g, perm[a]))
    def derived(group):
        generators = {mul(mul(a, b), inv(mul(b, a)))
                      for a, b in product(group, repeat=2)}
        gens = {chr(65+i): g for i, g in enumerate(sorted(generators))}
        return reachable(tuple(range(4)), gens, lambda g, x: mul(g, gens[x]))
    series = [full]
    for _ in range(3):
        series.append(derived(series[-1]))
    assert [len(g) for g in series] == [24, 12, 4, 1]
    subgroup = reachable(tuple(range(4)), h, lambda g, w: mul(g, image(w, perm)))
    assert {i for i in range(4) if all(g[i] == i for g in subgroup)} == {2}
    assert len(subgroup) == 6 and image(c, perm) in series[2]
    # Quotient action on the three partitions into pairs.
    pairs = [frozenset([frozenset([0, a]), frozenset(set(range(1, 4)) - {a})])
             for a in range(1, 4)]
    def on_pairs(g):
        return tuple(pairs.index(frozenset(frozenset(g[i] for i in s) for s in p))
                     for p in pairs)
    eta = {a: on_pairs(perm[a]) for a in 'ab'}
    M, Q = linear_test(h, eta)
    assert len(Q) == 6
    basis = {}
    for row in M:
        v = sum((t & 1) << i for i, t in enumerate(row))
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    assert len(basis) < len(M)
    print("derived depth: subgroup order", len(subgroup),
          "in S4, matrix rank mod 2", len(basis), "of", len(M))


def test_full_basis():
    """Compute commutators and words directly in finite affine groups.
    These are sample allowed factors, independent of issue times.
    """
    cases = [(3, 13), (7, 29), (11, 89)]
    total = obstructed = recovered = 0
    for pj, q in cases:
        scalar = next(s for s in range(2, q)
                      if len({pow(s, i, q) for i in range(2*pj)}) == 2*pj
                      and pow(s, 2*pj, q) == 1)
        def compose(g, h):
            x, u = g
            y, v = h
            return (x*y % q, (u+x*v) % q)
        def invert(g):
            x, u = g
            r = pow(x, q-2, q)
            return r, -u*r % q
        def comm(g, h):
            return compose(compose(g, h), invert(compose(h, g)))
        elements = list(product([pow(scalar, i, q) for i in range(2*pj)], range(3)))
        for a, b in product(elements, repeat=2):
            z = comm(a, b)
            # C_i(X)=X+X^3+...+X^(p_i-2).
            shift, correction = z, (1, 0)
            for n in range(1, 10):
                shift = compose(compose(a, shift), invert(a))
                if n % 2 == 0:
                    continue
                correction = compose(correction, shift)
                pi = n + 2
                if pi not in (3, 7, 11):
                    continue
                w = compose(correction, b)
                factor = sum(pow(-a[0], k, q) for k in range(pi)) % q
                newz = comm(a, w)
                assert newz == (1, factor*z[1] % q)
                if pi != pj:
                    assert factor
                    recovered_z = newz[1] * pow(factor, q-2, q) % q
                    coeff = sum(pow(a[0], t, q) for t in range(1, pi-1, 2))
                    assert compose((1, -coeff*recovered_z), w) == b
                    recovered += 1
                elif a == (scalar, 0) and b == (1, 1):
                    assert w == (1, 0) and not factor
                    obstructed += 1
                total += 1
    assert obstructed == len(cases) and recovered > 0
    print("full-basis affine tests:", total, "products,", recovered,
          "recoveries,", obstructed, "matching obstructions")


if __name__ == "__main__":
    test_types()
    test_finite_algebras()
    test_linked()
    test_covering()
    test_phase_failure()
    test_joint_exits((1, 2, 1))
    test_joint_exits((2, 1, 1))
    test_extension()
    test_diagonal()
    test_grids()
    test_paths_and_cover()
    test_linear_obstruction()
    test_path_products()
    test_binary_programs()
    test_laurent_refinements()
    test_derived_depth()
    test_full_basis()
    print("PASS: finite checks only")


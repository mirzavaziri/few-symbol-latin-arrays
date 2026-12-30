#!/usr/bin/env python3
"""Counting Latin arrays with few symbols: independent checks.

An n x n board is filled symbol by symbol, every symbol exactly once in each row and each column. Symbol m is a
permutation x_m (row -> column); the number of ways to place the next symbol is the number of permutations a
with a(i) != x_m(i) for all m and i, i.e. the number of perfect matchings of the complement of the forbidden
bipartite graph G. For the third symbol this is half a signed sum of menage numbers; for the fourth it is a
sum over leafless subgraphs of the cubic graph G weighted by universal numbers Phi_e(n).

This script recomputes these values from scratch, mostly by exhaustive counting, for the LatStep game
(https://latstep.arith.land), and prints PASS or FAIL for each claim. Python 3.8+, standard library only.
Exit status 0 exactly when every check passes.

    python3 few_symbol_latin_arrays.py          # all checks (about two minutes)
    python3 few_symbol_latin_arrays.py --quick  # without the n = 8 fourth-symbol totals (under 30 seconds)
"""
import itertools
import math
import random
import sys
import time
from fractions import Fraction

T0 = time.time()
RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print(('PASS' if ok else 'FAIL') + '  ' + name + (('   [' + detail + ']') if detail else ''), flush=True)


def section(title):
    print('\n== ' + title + '  (%.1f s)' % (time.time() - T0), flush=True)


fact = math.factorial
comb = math.comb


# ------------------------------------------------------------------ menage numbers, derangements

def U(s):
    """Touchard: U_0 = 2, U_s = sum_k (-1)^k 2s/(2s-k) C(2s-k, k) (s-k)!."""
    if s == 0:
        return 2
    return sum((-1) ** k * (2 * s * comb(2 * s - k, k) // (2 * s - k)) * fact(s - k) for k in range(s + 1))


def derangements(n):
    a, b = 1, 0
    if n == 0:
        return 1
    for i in range(2, n + 1):
        a, b = b, (i - 1) * (a + b)
    return b


# ------------------------------------------------------------------ permutations and counting

def count_avoid(n, forb):
    """Number of permutations a of range(n) with a(i) != f(i) for every f in forb (bitmask DP, a permanent)."""
    allowed = []
    for i in range(n):
        m = (1 << n) - 1
        for f in forb:
            m &= ~(1 << f[i])
        allowed.append(m)
    dp = {0: 1}
    for i in range(n):
        nd = {}
        al = allowed[i]
        for mask, v in dp.items():
            free = al & ~mask
            while free:
                b = free & -free
                free ^= b
                k = mask | b
                nd[k] = nd.get(k, 0) + v
        dp = nd
    return sum(dp.values())


def perms(n):
    return list(itertools.permutations(range(n)))


def inverse(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)


def compose(p, q):
    """(p o q)(i) = p(q(i))."""
    return tuple(p[v] for v in q)


def cycle_type(z):
    n, seen, t = len(z), [False] * len(z), []
    for i in range(n):
        if not seen[i]:
            l, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = z[j]
                l += 1
            t.append(l)
    return tuple(sorted(t, reverse=True))


def perp(a, b):
    return all(x != y for x, y in zip(a, b))


def D_type(lam):
    """Half the signed sum of U_|sum eps_j lambda_j| (eps in {+-1}, and also 0 on fixed points)."""
    opts = [(1, -1) if l >= 2 else (1, 0, -1) for l in lam]
    tot = sum(U(abs(sum(e * l for e, l in zip(eps, lam)))) for eps in itertools.product(*opts))
    assert tot % 2 == 0
    return tot // 2


def D_signed(x, y):
    """The literal signed sum: (1/2) sum over phi: [n] -> {-1, 0, 1} compatible with x and y of U_|sum phi|.

    phi is compatible if phi(x(i)) = phi(y(i)) for all i, and phi(j) = 0 only when x^-1(j) = y^-1(j).
    """
    n = len(x)
    xi, yi = inverse(x), inverse(y)
    tot = 0
    for phi in itertools.product((-1, 0, 1), repeat=n):
        if any(phi[x[i]] != phi[y[i]] for i in range(n)):
            continue
        if any(phi[j] == 0 and xi[j] != yi[j] for j in range(n)):
            continue
        tot += U(abs(sum(phi)))
    assert tot % 2 == 0
    return tot // 2


def R3(n):
    """Three-line rectangles with first row fixed: (1/2) sum_j C(n, j) D_j D_{n-j} U_|n-2j|."""
    t = sum(comb(n, j) * derangements(j) * derangements(n - j) * U(abs(n - 2 * j)) for j in range(n + 1))
    return t // 2


# ------------------------------------------------------------------ polynomials in t, the functional L(t^j) = j!

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(a, c):
    return [c * x for x in a]


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def lag(p):
    return sum(c * fact(j) for j, c in enumerate(p))


def series_mul(A, B, N):
    """Product of power series in s whose coefficients are numbers, truncated at s^N."""
    out = [0] * (N + 1)
    for i in range(min(N + 1, len(A))):
        if A[i]:
            for j in range(min(N + 1 - i, len(B))):
                out[i + j] += A[i] * B[j]
    return out


def pow_series(c, k, N):
    """(1 + c s)^k as a power series (k may be negative), truncated at s^N."""
    out = []
    for i in range(N + 1):
        # generalized binomial C(k, i)
        num = 1
        for r in range(i):
            num *= (k - r)
        out.append(Fraction(num, fact(i)) * c ** i)
    return [int(x) if x.denominator == 1 else x for x in out]


def inv_quadratic_t(a, b, N):
    """Coefficients (polynomials in t) of 1/(1 + (a - t) s + b s^2) up to s^N."""
    c = [[1]]
    for i in range(1, N + 1):
        prev = c[i - 1]
        term = pscale(pmul([a, -1], prev), -1)
        if i >= 2:
            term = padd(term, pscale(c[i - 2], -b))
        c.append(term)
    return c


def next_symbol_formula(n, k, Z):
    """L([s^n] (1 - q^2 s^2) Z(s) / ((1 - s)^{(k-2)n} (1 + (2q - t) s + q^2 s^2))), q = k - 1."""
    q = k - 1
    num = series_mul([1, 0, -q * q], Z, n)
    num = series_mul(num, pow_series(-1, -(k - 2) * n, n), n)
    den = inv_quadratic_t(2 * q, q * q, n)
    poly = [0]
    for i in range(n + 1):
        if num[i]:
            poly = padd(poly, pscale(den[n - i], num[i]))
    val = lag(poly)
    return int(val) if isinstance(val, int) or val.denominator == 1 else val


def Phi(e, n):
    """Phi_e(n) = sum_j j! [s^(n-e-j)] (1 - 2s) / ((1 - s)^n (1 + 2s)^(2j+1))."""
    m = n - e
    t = 0
    for j in range(m + 1):
        N = m - j
        ser = series_mul([1, -2], pow_series(-1, -n, N), N)
        ser = series_mul(ser, pow_series(2, -(2 * j + 1), N), N)
        t += fact(j) * ser[N]
    return int(t)


def Phi_lag(e, n):
    """Phi_e(n) = L([s^(n-e)] (1 - 4 s^2) / ((1 - s)^n (1 + (4 - t) s + 4 s^2)))."""
    m = n - e
    num = series_mul([1, 0, -4], pow_series(-1, -n, m), m)
    den = inv_quadratic_t(4, 4, m)
    poly = [0]
    for i in range(m + 1):
        if num[i]:
            poly = padd(poly, pscale(den[m - i], num[i]))
    return int(lag(poly))


# ------------------------------------------------------------------ the forbidden graph

def graph_edges(n, xs):
    """Edges (row i, column x(i)) of the forbidden bipartite graph; vertices rows 0..n-1, columns n..2n-1."""
    return [(i, n + x[i]) for x in xs for i in range(n)]


def matching_numbers(n, xs):
    """m_j(G): number of j-edge matchings of the forbidden graph (DP over rows with a column mask)."""
    nbrs = [[x[i] for x in xs] for i in range(n)]
    dp = {0: 1}
    for i in range(n):
        nd = dict(dp)
        for mask, v in dp.items():
            for c in nbrs[i]:
                if not mask >> c & 1:
                    k = mask | 1 << c
                    nd[k] = nd.get(k, 0) + v
        dp = nd
    m = [0] * (n + 1)
    for mask, v in dp.items():
        m[bin(mask).count('1')] += v
    return m


_POW_CACHE = {}


def _pow_cached(c, k, N):
    key = (c, k, N)
    if key not in _POW_CACHE:
        _POW_CACHE[key] = [int(x) for x in pow_series(c, k, N)]
    return _POW_CACHE[key]


def Z_from_matchings(n, d, mj, top=None):
    """Z_G(s) = (1 - s)^(m - N) (1 + q s)^N M_G(-s/(1 + q s)^2) for a d-regular graph, N = 2n, m = dn.

    Coefficients up to s^top (default: all, up to s^m)."""
    q, N, m = d - 1, 2 * n, d * n
    top = m if top is None else top
    Z = [0] * (top + 1)
    for j, c in enumerate(mj):
        if not c or j > top:
            continue
        p = _pow_cached(q, N - 2 * j, top - j)
        sgn = c * (-1) ** j
        for i, v in enumerate(p):
            Z[j + i] += sgn * v
    return series_mul(Z, _pow_cached(-1, m - N, top), top)


def Z_leafless(V, edges, d):
    """Z_G(s) = sum over leafless edge sets H of w(H) s^|H|, by enumerating all edge subsets."""
    m = len(edges)
    inc = [0] * V
    for k, (a, b) in enumerate(edges):
        inc[a] |= 1 << k
        inc[b] |= 1 << k
    Z = [Fraction(0)] * (m + 1)
    for mask in range(1 << m):
        w = 1
        nv = 0
        ok = True
        for v in range(V):
            dg = bin(mask & inc[v]).count('1')
            if dg == 1:
                ok = False
                break
            if dg:
                nv += 1
                w *= dg - 1
        if not ok:
            continue
        e = bin(mask).count('1')
        Z[e] += (-1) ** ((e - nv) % 2) * w
    return [int(z) for z in Z]


def four_cycles(n, xs):
    nb = [set(x[i] for x in xs) for i in range(n)]
    return sum(comb(len(nb[a] & nb[b]), 2) for a in range(n) for b in range(a + 1, n))


def four_cycles_formula(x, y, w):
    """2-cycles of x^-1 y, x^-1 w, y^-1 w plus fixed points of w^-1 x y^-1 x, x^-1 y w^-1 y, y^-1 w x^-1 w."""
    def two_cycles(p):
        return sum(1 for i in range(len(p)) if p[i] != i and p[p[i]] == i) // 2

    def fixed(p):
        return sum(1 for i in range(len(p)) if p[i] == i)
    xi, yi, wi = inverse(x), inverse(y), inverse(w)
    return (two_cycles(compose(xi, y)) + two_cycles(compose(xi, w)) + two_cycles(compose(yi, w))
            + fixed(compose_all((wi, x, yi, x))) + fixed(compose_all((xi, y, wi, y))) + fixed(compose_all((yi, w, xi, w))))


def compose_all(ps):
    r = ps[-1]
    for p in reversed(ps[:-1]):
        r = compose(p, r)
    return r


def small_subgraph_counts(n, xs):
    """(q, C6, K, R): 4-cycles, 6-cycles, copies of K_{2,3}, and pairs of 4-cycles sharing exactly one edge."""
    nb = [set(x[i] for x in xs) for i in range(n)]
    cnb = [set() for _ in range(n)]
    for i in range(n):
        for c in nb[i]:
            cnb[c].add(i)
    cyc4 = []
    for a in range(n):
        for b in range(a + 1, n):
            for c1, c2 in itertools.combinations(sorted(nb[a] & nb[b]), 2):
                cyc4.append(frozenset([(a, c1), (b, c1), (a, c2), (b, c2)]))
    q = len(cyc4)
    R = sum(1 for A, B in itertools.combinations(cyc4, 2) if len(A & B) == 1)
    K = sum(1 for a in range(n) for b in range(a + 1, n) if len(nb[a] & nb[b]) == 3)
    K += sum(1 for a in range(n) for b in range(a + 1, n) if len(cnb[a] & cnb[b]) == 3)
    c6 = 0
    for a, b, c in itertools.permutations(range(n), 3):
        for c1 in nb[a] & nb[b]:
            for c2 in nb[b] & nb[c]:
                if c2 == c1:
                    continue
                for c3 in nb[c] & nb[a]:
                    if c3 != c1 and c3 != c2:
                        c6 += 1
    return q, c6 // 6, K, R


# ------------------------------------------------------------------ the tree basis

def poly_matching(n_vertices, edges):
    """mu_G(x) = sum_j (-1)^j m_j x^(N - 2j), coefficients from x^0 upward (all matchings enumerated)."""
    adj = {}
    m = [0] * (n_vertices // 2 + 1)

    def rec(k, used, size):
        if k == len(edges):
            m[size] += 1
            return
        rec(k + 1, used, size)
        a, b = edges[k]
        if not (used >> a & 1) and not (used >> b & 1):
            rec(k + 1, used | 1 << a | 1 << b, size + 1)
    rec(0, 0, 0)
    mu = [0] * (n_vertices + 1)
    for j, c in enumerate(m):
        mu[n_vertices - 2 * j] += (-1) ** j * c
    return mu, m


def tree_basis(d, R):
    """A_0 = 1, A_1 = x, A_2 = x^2 - d, A_{r+1} = x A_r - (d - 1) A_{r-1}."""
    A = [[1], [0, 1], [-d, 0, 1]]
    for r in range(2, R):
        A.append(padd(pmul([0, 1], A[r]), pscale(A[r - 1], -(d - 1))))
    return A[:R + 1]


def tree_coeffs(p, d):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    A = tree_basis(d, len(p))
    c = [0] * len(p)
    for r in range(len(p) - 1, -1, -1):
        c[r] = p[r] if r < len(p) else 0
        if c[r]:
            p = padd(p, pscale(A[r], -c[r]))
    return c


def ballot(n, i):
    return comb(n + i, i) - (2 * comb(n + i - 1, i - 1) if i >= 1 else 0)


# ------------------------------------------------------------------ helpers for exhaustive enumeration

def derangement_reps(n):
    """One derangement per cycle type, with the number of derangements of that type."""
    reps, size = {}, {}
    for z in perms(n):
        if any(v == i for i, v in enumerate(z)):
            continue
        t = cycle_type(z)
        size[t] = size.get(t, 0) + 1
        reps.setdefault(t, z)
    return reps, size


def heawood():
    """Points vs lines of the Fano plane {i, i+1, i+3} mod 7, as three permutations row -> column."""
    lines = [sorted(((i + k) % 7 for k in (0, 1, 3))) for i in range(7)]
    inc = [[l for l in range(7) if p in lines[l]] for p in range(7)]
    # split the 3-regular incidence graph into three perfect matchings
    for x in itertools.permutations(range(7)):
        if all(x[p] in inc[p] for p in range(7)):
            for y in itertools.permutations(range(7)):
                if all(y[p] in inc[p] and y[p] != x[p] for p in range(7)):
                    w = tuple(next(l for l in inc[p] if l not in (x[p], y[p])) for p in range(7))
                    if sorted(w) == list(range(7)):
                        return x, y, w
    return None


# ------------------------------------------------------------------ the checks

def run(quick):
    section('Menage numbers and double derangements')
    Us = [U(s) for s in range(11)]
    check('U_0, ..., U_10 = 2, -1, 0, 1, 2, 13, 80, 579, 4738, 43387, 439792',
          Us == [2, -1, 0, 1, 2, 13, 80, 579, 4738, 43387, 439792], str(Us))
    bad = [s for s in range(2, 9)
           if sum(1 for p in perms(s) if all(v != i and v != (i + 1) % s for i, v in enumerate(p))) != U(s)]
    check('U_s counts a in S_s with a(i) != i, i + 1 (mod s), 2 <= s <= 8', not bad, str(bad))
    bad = []
    for s in range(0, 9):
        for th in (0.3, 1.1, 2.0):
            t = 4 * math.cos(th) ** 2
            Q = 2 if s == 0 else sum((-1) ** k * Fraction(2 * s, 2 * s - k) * comb(2 * s - k, k) * t ** (s - k)
                                     for k in range(s + 1))
            if abs(float(Q) - 2 * math.cos(2 * s * th)) > 1e-9:
                bad.append(s)
    check('Q_s(4 cos^2 theta) = 2 cos(2 s theta), s <= 8', not bad)
    check('U_2 = 0, U_0 = U_4 = 2, U_1 + U_3 = 0', U(2) == 0 and U(0) == U(4) == 2 and U(1) + U(3) == 0)
    T1 = {4: {(4,): 2, (2, 2): 4}, 5: {(5,): 13, (3, 2): 12},
          6: {(6,): 80, (4, 2): 80, (3, 3): 82, (2, 2, 2): 80},
          7: {(7,): 579, (5, 2): 580, (4, 3): 578, (3, 2, 2): 580},
          8: {(8,): 4738, (6, 2): 4740, (5, 3): 4738, (4, 4): 4740, (4, 2, 2): 4744, (3, 3, 2): 4740, (2, 2, 2, 2): 4752}}
    for n in range(4, 9):
        reps, _ = derangement_reps(n)
        e = tuple(range(n))
        got = {t: count_avoid(n, [e, z]) for t, z in reps.items()}
        sig = {t: D_type(t) for t in reps}
        check('Table 1 values, n = %d: D_n(e, z) for every fixed-point-free cycle type, direct count = signed sum = %s'
              % (n, ', '.join('%s:%d' % (''.join(map(str, t)) if n < 10 else t, v) for t, v in T1[n].items())),
              got == T1[n] and sig == T1[n], 'count %s' % got)
    check('D_5(e, c_3) = U_1 + 2U_2 + 3U_3 + 2U_4 + U_5 = 19',
          D_type((3, 1, 1)) == 19 and count_avoid(5, [tuple(range(5)), (1, 2, 0, 3, 4)]) == 19
          and U(1) + 2 * U(2) + 3 * U(3) + 2 * U(4) + U(5) == 19)
    rng = random.Random(12345)
    bad = []
    trials = 150 if quick else 600
    for t in range(trials):
        n = 2 + t % 7
        x = list(range(n)); rng.shuffle(x)
        y = list(range(n)); rng.shuffle(y)
        x, y = tuple(x), tuple(y)
        d = count_avoid(n, [x, y])
        if d != D_signed(x, y) or d != D_type(cycle_type(compose(inverse(x), y))):
            bad.append((x, y))
    check('signed sum over compatible phi: [n] -> {-1, 0, 1} = direct count, %d random pairs (fixed points allowed), '
          '2 <= n <= 8' % trials, not bad, str(bad[:2]))
    bad, worst = [], None
    for n in range(6, 31):
        Un = U(n)
        for lam in partitions_min2(n):
            dev = abs(D_type(lam) - Un)
            if dev > 2 ** (n / 2) * fact(n - 4):
                bad.append((n, lam))
        worst = max(abs(Fraction(D_type(lam), Un) - 1) for lam in partitions_min2(n))
    check('|D_n(x, y) - U_n| <= 2^(n/2) (n-4)! for every pair x perp y (all fixed-point-free cycle types), '
          '6 <= n <= 30', not bad and worst < Fraction(1, 10 ** 4), 'n = 30: max |D_n/U_n - 1| = %.2e' % float(worst))
    section('Arrays with three symbols')
    A3 = {3: 2, 4: 24, 5: 552, 6: 21280, 7: 1073760, 8: 70299264, 9: 5792853248, 10: 587159944704}
    check('R_3(n) = (1/2) sum C(n, j) D_j D_{n-j} U_|n-2j| for n = 3..10: %s' % list(A3.values()),
          all(R3(n) == v for n, v in A3.items()), str([R3(n) for n in A3]))
    bad = []
    for n in range(3, 8):
        reps, size = derangement_reps(n)
        e = tuple(range(n))
        tot = sum(size[t] * count_avoid(n, [e, z]) for t, z in reps.items())
        if tot != R3(n):
            bad.append(n)
    check('R_3(n) = number of three-line rectangles with first row fixed, by direct count, n <= 7', not bad, str(bad))
    # generating function: sum R_3(n) u^n / n! = L( e^{(2-t)u} / (1 + (2-t)u + u^2) )
    Nmax = 10
    ex = [[Fraction(1)]]
    for n in range(1, Nmax + 1):
        ex.append(pscale(pmul([2, -1], ex[-1]), Fraction(1, n)))   # (2-t)^n / n!
    inv = inv_quadratic_t(2, 1, Nmax)                             # 1/(1 + (2-t)u + u^2)
    gf = []
    for n in range(Nmax + 1):
        poly = [0]
        for i in range(n + 1):
            poly = padd(poly, pmul(ex[i], inv[n - i]))
        gf.append(lag(poly) * fact(n))
    check('generating function L(e^{(2-t)u}/(1 + (2-t)u + u^2)) gives R_3(n), n <= 10',
          all(gf[n] == R3(n) for n in range(1, Nmax + 1)), str([int(g) for g in gf[1:]]))
    check('Table 3 values A_3(n) = n! R_3(n): 576, 66240, 15321600, 5411750400, 2834466324480 (n = 4..8)',
          [fact(n) * R3(n) for n in range(4, 9)] == [576, 66240, 15321600, 5411750400, 2834466324480])

    section('Leafless subgraphs and the integral formula for every step')
    rng = random.Random(7)
    bad, ngraphs = [], 0
    cases = [(4, 2), (5, 2), (6, 2), (4, 3), (5, 3), (4, 4)] + ([] if quick else [(6, 3), (5, 4)])
    for n, k in cases:
        for rep in range(3 if (n, k) not in ((6, 3), (5, 4)) else 1):
            xs = random_rectangle(n, k, rng)
            V = 2 * n
            edges = graph_edges(n, xs)
            Zl = Z_leafless(V, edges, k)
            Zm = Z_from_matchings(n, k, matching_numbers(n, xs))
            ngraphs += 1
            if Zl != Zm:
                bad.append((n, k, 'WF'))
            if next_symbol_formula(n, k, Zl) != count_avoid(n, xs):
                bad.append((n, k, 'integral'))
    check('leafless expansion (all edge subsets enumerated) = (1-s)^(m-N) (1+qs)^N M_G(-s/(1+qs)^2), and the '
          'integral formula = direct count of the next symbol (%d random rectangles, k = 2, 3, 4)' % ngraphs, not bad, str(bad))
    bad = []
    for n, k in [(6, 3), (7, 3), (7, 4), (8, 4), (8, 5), (9, 3)]:
        for rep in range(4):
            xs = random_rectangle(n, k, rng)
            Z = Z_from_matchings(n, k, matching_numbers(n, xs))
            if next_symbol_formula(n, k, Z) != count_avoid(n, xs):
                bad.append((n, k))
            if any(Z[e] for e in range(1, 4)):
                bad.append((n, k, 'short'))
    check('integral formula (with Z_G from the matching numbers) = direct count, n <= 9, k = 3, 4, 5; no leafless '
          'subgraph with 1, 2 or 3 edges', not bad, str(bad))
    bad = []
    for n in range(3, 8):
        for rep in range(5):
            x1, x2 = random_rectangle(n, 2, rng)
            lam = cycle_type(compose(inverse(x1), x2))
            Z = [0] * (2 * n + 1)
            for sub in itertools.product((0, 1), repeat=len(lam)):
                Z[sum(2 * l for l, s in zip(lam, sub) if s)] += 1
            if Z != Z_from_matchings(n, 2, matching_numbers(n, [x1, x2])):
                bad.append(n)
    check('k = 2: Z_G(s) = prod (1 + s^(2 lambda)) over the cycles of x_1^-1 x_2', not bad)

    section('The tree basis: nonnegative coefficients, ballot numbers for cubic graphs')
    bad = []
    for trial in range(60):
        V = rng.randint(2, 9)
        d = rng.randint(2, 4)
        edges = random_graph_maxdeg(V, d, rng)
        mu, _ = poly_matching(V, edges)
        c = tree_coeffs(mu, d)
        back = [0]
        for A, cc in zip(tree_basis(d, len(c)), c):
            back = padd(back, pscale(A, cc))
        if any(x < 0 for x in c) or padd(back, pscale(mu, -1)) != [0] * len(padd(back, mu)):
            bad.append((V, d, edges))
    check('mu_G has nonnegative integer coefficients in the tree basis A_r (60 random graphs of max degree <= d, d = 2, 3, 4)',
          not bad, str(bad[:1]))
    bad = []
    for n in range(3, 8):
        for rep in range(4):
            xs = random_rectangle(n, 3, rng)
            V = 2 * n
            edges = graph_edges(n, xs)
            mj = matching_numbers(n, xs)
            mu = [0] * (V + 1)
            for j, cc in enumerate(mj):
                mu[V - 2 * j] += (-1) ** j * cc
            c = tree_coeffs(mu, 3)
            q = four_cycles(n, xs)
            want = [ballot(n, 0), ballot(n, 1), ballot(n, 2), ballot(n, 3), ballot(n, 4) + q, ballot(n, 5) + (n - 1) * q]
            got = [c[V - 2 * j] if V - 2 * j >= 0 else None for j in range(6)]
            if got[:min(6, n + 1)] != want[:min(6, n + 1)] or any(x < 0 for x in c):
                bad.append((n, got, want))
            # full statement: generating function (1 - 2s)/(1 - s)^(n+1) Z_G(s)
            Z = Z_from_matchings(n, 3, mj)
            ser = series_mul(series_mul([1, -2], pow_series(-1, -(n + 1), n), n), Z, n)
            if [c[V - 2 * j] for j in range(n + 1)] != [int(x) for x in ser[:n + 1]]:
                bad.append((n, 'gf'))
    check('cubic bipartite: c_{2n-2j} = b(n, j) for j <= 3, b(n, 4) + q(G), b(n, 5) + (n-1) q(G), and the whole '
          'sequence is (1 - 2s)/(1 - s)^(n+1) Z_G(s), n = 3..7', not bad, str(bad[:2]))

    section('The fourth symbol')
    PHI = {5: [-8, -3, 2, 2, 2, 1], 6: [-18, -4, 4, 7, 5, 3, 1], 7: [32, -2, 16, 20, 16, 9, 4, 1],
           8: [883, 96, 64, 66, 50, 30, 14, 5, 1]}
    for n, row in PHI.items():
        got = [Phi(e, n) for e in range(n + 1)]
        got2 = [Phi_lag(e, n) for e in range(n + 1)]
        check('Table 2 values Phi_e(%d) = %s (both expressions)' % (n, row), got == row and got2 == row, str(got))
    P0 = [-2, -1, 0, -5, -8, -18, 32, 883, 10776, 121898, 1427104, 17794974, 237826352]
    got = [Phi(0, n) for n in range(1, 14)]
    check('Phi_0(n), n = 1..13 = %s' % P0, got == P0 and [Phi_lag(0, n) for n in range(1, 14)] == P0, str(got))
    e5, y5 = (0, 1, 2, 3, 4), (1, 2, 3, 4, 0)
    wa, wb = (2, 3, 4, 0, 1), (2, 0, 4, 1, 3)
    ok = all(cycle_type(compose(inverse(a), b)) == (5,) for w in (wa, wb) for a, b in ((e5, y5), (e5, w), (y5, w)))
    da, db = count_avoid(5, [e5, y5, wa]), count_avoid(5, [e5, y5, wb])
    qa, qb = four_cycles(5, [e5, y5, wa]), four_cycles(5, [e5, y5, wb])
    check('n = 5, x = e, y = 23451: w = 34512 and 31524 (all quotients 5-cycles) give 2 and 4 next placements, '
          '4-cycles 5 and 6, and D_5 = -8 + 2 q(G)', ok and (da, db, qa, qb) == (2, 4, 5, 6)
          and da == Phi(0, 5) + Phi(4, 5) * qa and db == Phi(0, 5) + Phi(4, 5) * qb)
    bad = []
    for t in range(200):
        n = 3 + t % 6
        x, y, w = random_rectangle(n, 3, rng)
        if four_cycles(n, [x, y, w]) != four_cycles_formula(x, y, w):
            bad.append((x, y, w))
    check('number of 4-cycles = 2-cycles of the three quotients + fixed points of the three products (200 random '
          'rectangles)', not bad, str(bad[:1]))
    VALS = {4: [1], 5: [2, 4], 6: [17, 18, 20, 36], 7: [144, 148]}
    A4 = {4: 576, 5: 161280, 6: 283046400, 7: 782137036800}
    LOOP = {4: {4: 144}, 5: {4: 2880}, 6: {4: 110880, 6: 221760}, 7: {4: 5453280, 6: 11437440, 7: -12176640}}
    for n in range(4, 8):
        reps, size = derangement_reps(n)
        e = tuple(range(n))
        vals, r4, loop, r3, bad7, graphs = set(), 0, {}, 0, [], 0
        for t, y in reps.items():
            for w in perms(n):
                if not perp(w, e) or not perp(w, y):
                    continue
                d = count_avoid(n, [e, y, w])
                vals.add(d)
                r4 += size[t] * d
                r3 += size[t]
                graphs += 1
                Z = Z_from_matchings(n, 3, matching_numbers(n, [e, y, w]))
                for k in range(1, n + 1):
                    if Z[k]:
                        loop[k] = loop.get(k, 0) + size[t] * Z[k]
                if sum(Z[k] * Phi(k, n) for k in range(n + 1)) != d:
                    bad7.append('expansion')
                if n == 7:
                    q, c6, K, R = small_subgraph_counts(n, [e, y, w])
                    if d != 32 + 16 * q + 4 * (c6 - 4 * K) - 4 * R:
                        bad7.append((y, w))
        check('n = %d: the fourth symbol has exactly %s placements, over every rectangle (%d graphs)' % (n, VALS[n], graphs),
              sorted(vals) == VALS[n], str(sorted(vals)))
        check('n = %d: A_4(n) = %d, and the loop expansion L_e(n) = %s with L_0(n) = R_3(n)' % (n, A4[n], LOOP[n]),
              fact(n) * r4 == A4[n] and {k: v for k, v in loop.items() if k <= 8} == LOOP[n] and r3 == R3(n)
              and r4 == R3(n) * Phi(0, n) + sum(v * Phi(k, n) for k, v in loop.items()),
              'A_4 = %d, L = %s' % (fact(n) * r4, loop))
        if n == 7:
            check('n = 7: D_7 = 32 + 16 q + 4(C_6 - 4K) - 4R on every graph (6-cycles, copies of K_{2,3}, pairs of '
                  '4-cycles sharing one edge), and the leafless expansion with Phi_e(7) holds', not bad7, str(bad7[:2]))
            check('every 7 x 7 zero-one matrix with all line sums 4 has permanent 144 or 148 (all such matrices are '
                  'J - A_G for a cubic G, covered here up to relabelling)', sorted(vals) == [144, 148])
    hx = heawood()
    q, c6, K, R = small_subgraph_counts(7, list(hx))
    check('Heawood graph: no 4-cycles, 28 six-cycles, and 144 placements of the fourth symbol',
          (q, c6) == (0, 28) and count_avoid(7, list(hx)) == 144 and 32 + 4 * c6 == 144)
    if not quick:
        n = 8
        reps, size = derangement_reps(n)
        e = tuple(range(n))
        r4, L4, loop = 0, 0, {}
        for t, y in reps.items():
            for w in perms(n):
                if perp(w, e) and perp(w, y):
                    r4 += size[t] * count_avoid(n, [e, y, w])
                    L4 += size[t] * four_cycles(n, [e, y, w])
                    Z = Z_from_matchings(n, 3, matching_numbers(n, [e, y, w]), 8)
                    for k in range(1, 9):
                        loop[k] = loop.get(k, 0) + size[t] * Z[k]
        want = {4: 350574336, 6: 753005568, 7: -667312128, 8: 1582511616}
        check('n = 8: A_4(8) = 3563924952268800, L_4(8) = 350574336 (4-cycles counted directly), and '
              'L_e(8) = %s' % want, fact(8) * r4 == 3563924952268800 and L4 == 350574336
              and {k: v for k, v in loop.items() if v} == want
              and r4 == R3(8) * Phi(0, 8) + sum(v * Phi(k, 8) for k, v in loop.items()),
              'A_4 = %d, L_4 = %d, L = %s' % (fact(8) * r4, L4, loop))
    # Latin squares of order 6 from four-line rectangles, and the last two symbols
    n = 6
    reps, size = derangement_reps(n)
    e = tuple(range(n))
    total, bad = 0, []
    P6 = perms(n)
    for t, y in reps.items():
        for w in P6:
            if not (perp(w, e) and perp(w, y)):
                continue
            for v in P6:
                if not (perp(v, e) and perp(v, y) and perp(v, w)):
                    continue
                c = complement_cycles(n, [e, y, w, v])
                ways = count_avoid(n, [e, y, w, v])
                if ways != 2 ** c:
                    bad.append((y, w, v))
                total += size[t] * ways
    check('k = n - 2: the next symbol has 2^c placements (c cycles of the complement), all four-line rectangles of '
          'order 6', not bad)
    check('extending every four-line rectangle of order 6 gives 812851200 Latin squares', fact(6) * total == 812851200,
          str(fact(6) * total))
    bad = []
    for n in range(3, 8):
        xs = random_rectangle(n, n - 1, rng)
        if count_avoid(n, xs) != 1:
            bad.append(n)
    check('k = n - 1: exactly one placement (random rectangles, n <= 7)', not bad)
    r = Fraction(Phi(4, 18), Phi(0, 18))
    check('n = 18: q Phi_4/Phi_0 = 3.56e-5, 8.90e-5, 1.25e-4 for q = 2, 5, 7',
          ['%.2e' % (q * float(r)) for q in (2, 5, 7)] == ['3.56e-05', '8.90e-05', '1.25e-04'],
          ', '.join('%.3e' % (q * float(r)) for q in (2, 5, 7)))
    print('INFO  not rerun here: the deviations 3.77e-5, 9.07e-5, 1.26e-4 of three random rectangles of order 18')


def partitions_min2(n, mx=None):
    """Partitions of n into parts >= 2 (cycle types of derangements)."""
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for a in range(min(n, mx), 1, -1):
        for rest in partitions_min2(n - a, a):
            yield (a,) + rest


def random_rectangle(n, k, rng):
    """k pairwise perpendicular permutations (rows of a random k x n Latin rectangle), by rejection row by row."""
    while True:
        xs = []
        ok = True
        for _ in range(k):
            for attempt in range(2000):
                p = list(range(n))
                rng.shuffle(p)
                if all(perp(p, x) for x in xs):
                    xs.append(tuple(p))
                    break
            else:
                ok = False
                break
        if ok:
            return xs


def random_graph_maxdeg(V, d, rng):
    deg = [0] * V
    edges = []
    pairs = [(a, b) for a in range(V) for b in range(a + 1, V)]
    rng.shuffle(pairs)
    for a, b in pairs:
        if deg[a] < d and deg[b] < d and rng.random() < 0.6:
            edges.append((a, b))
            deg[a] += 1
            deg[b] += 1
    return edges


def complement_cycles(n, xs):
    """Number of cycles of the bipartite complement of G when it is 2-regular."""
    nb = [[c for c in range(n) if all(x[i] != c for x in xs)] for i in range(n)]
    seen_rows = set()
    cycles = 0
    for r0 in range(n):
        if r0 in seen_rows:
            continue
        cycles += 1
        r, c = r0, nb[r0][0]
        while True:
            seen_rows.add(r)
            r2 = next(i for i in range(n) if i != r and c in nb[i])
            c2 = nb[r2][0] if nb[r2][1] == c else nb[r2][1]
            r, c = r2, c2
            if r == r0:
                break
    return cycles


def main():
    run('--quick' in sys.argv)
    el = time.time() - T0
    print('\n%d checks, %d passed, %d failed, %.0f s' % (len(RESULTS), sum(RESULTS), len(RESULTS) - sum(RESULTS), el))
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.exit(main())

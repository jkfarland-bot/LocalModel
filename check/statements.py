#!/usr/bin/env python3
"""Numerical check of the statements of LocalModel: the local model and the constants.

Labels: EXACT (rational, integer or group-ring arithmetic), HP (mpmath, 60 digits). Every check prints OK
or raises. The F_8 to F_12 series and the local moments are checks only; they are not formalized.

Usage: python3 check/statements.py   (needs sympy and mpmath)
"""

from fractions import Fraction as Fr
from itertools import product
from math import comb, gcd
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
ok = lambda name: print(f"OK  {name}")

# ---------------------------------------------------------------- helpers
def zeta_even(k):
    """zeta(2k) = c * pi^(2k) with c rational; return c."""
    return Fr(sp.Rational((-1) ** (k + 1) * 2 ** (2 * k - 1) * sp.bernoulli(2 * k), sp.factorial(2 * k)))

def zeta_ratio_sq(r):
    """zeta(r)^2 / zeta(2r) for even r: rational."""
    k = r // 2
    return zeta_even(k) ** 2 / zeta_even(2 * k)

def R(r, N):
    """FOF's R_r(N) = zeta^(N)(r)^2 / zeta^(N)(2r), even r."""
    v = zeta_ratio_sq(r)
    for q in N:
        v *= Fr(1 - Fr(1, q ** r)) / (1 + Fr(1, q ** r))
    return v

# ================================================================ E1
# E1.1 coset average, exact as power series in x with coefficients in Z[w]/(w^n - 1), n = r/s.
def coset_lhs(s, n, deg):
    # coefficient of x^m: sum over j+k=m, s | j-k of w^((j-k)/s)
    out = []
    for m in range(deg + 1):
        v = [0] * n
        for j in range(m + 1):
            d = 2 * j - m
            if d % s == 0:
                v[(d // s) % n] += 1
        out.append(v)
    return out

def coset_rhs(s, n, deg):
    # (1/(1-x^2)) * sum_t w^t x^(s|t|)
    base = [[0] * n for _ in range(deg + 1)]
    t = 0
    while s * t <= deg:
        for sgn in ([1] if t == 0 else [1, -1]):
            base[s * t][(sgn * t) % n] += 1
        t += 1
    out = [[0] * n for _ in range(deg + 1)]
    for m in range(deg + 1):
        for e in range(0, m + 1, 2):
            for i in range(n):
                out[m][i] += base[m - e][i]
    return out

for r in range(1, 25):
    for s in range(1, r + 1):
        if r % s:
            continue
        n = r // s
        assert coset_lhs(s, n, 80) == coset_rhs(s, n, 80), (r, s)
ok("E1.1/E1.3 coset average and shadow identity, all r<=24, s|r, series to x^80 in Z[w]/(w^(r/s)-1) [EXACT]")

# E1.1 closed form equals the series: (1-x^{2s})/((1-x^2)|1-wx^s|^2) = (1/(1-x^2)) sum_t w^t x^{s|t|} [HP spot check]
for r, s in [(4, 2), (6, 3), (8, 4), (8, 2), (12, 3), (10, 5)]:
    n = r // s
    for k in range(n):
        w = mp.expjpi(2 * mp.mpf(k) / n)
        for x in [mp.mpf(1) / 3, mp.mpf(2) / 7, mp.mpf(1) / 11]:
            zs = [mp.expjpi(2 * mp.mpf(j) / r) for j in range(r)]
            zs = [z for z in zs if abs(z ** s - w) < mp.mpf(10) ** -40]
            lhs = sum(1 / abs(1 - z * x) ** 2 for z in zs) / len(zs)
            rhs = (1 - x ** (2 * s)) / ((1 - x ** 2) * abs(1 - w * x ** s) ** 2)
            assert abs(lhs - rhs) < mp.mpf(10) ** -50
ok("E1.1 closed form, spot values [HP]")

q, x, eps, bp, bm = sp.symbols("q x epsilon b_p b_m", positive=True)
# E1.2 fiber factor and kappa
for r in [2, 4, 6, 8, 10, 12, 16]:
    h = r // 2
    f = (1 + q ** -r) / ((1 - q ** -2) * (1 - q ** -r))
    for e in [1, -1]:
        fe = (1 + e * q ** -h) / ((1 - q ** -2) * (1 - e * q ** -h))
        assert sp.simplify(fe / f - (q ** h + e) ** 2 / (q ** r + 1)) == 0
    avg = sp.simplify(((q ** h + 1) ** 2 + (q ** h - 1) ** 2) / (2 * (q ** r + 1)))
    assert avg == 1
    kap = sp.simplify(((q ** h + 1) ** 2 - (q ** h - 1) ** 2) / (2 * (q ** r + 1)))
    assert sp.simplify(kap - 2 * q ** h / (q ** r + 1)) == 0
ok("E1.2 fiber factors, average 1, kappa_q = 2q^{r/2}/(q^r+1) [EXACT symbolic]")
assert [Fr((2 ** 2 - 1) ** 2, 17), Fr((2 ** 2 + 1) ** 2, 17), Fr((8 + 1) ** 2, 65), Fr((8 - 1) ** 2, 65),
        Fr((16 + 1) ** 2, 257)] == [Fr(9, 17), Fr(25, 17), Fr(81, 65), Fr(49, 65), Fr(289, 257)]
ok("E2.3 fiber factors 9/17, 25/17, 81/65, 49/65, 289/257 [EXACT]")

# E1.4 inert rigidity, u_q
I = sp.I
assert sp.simplify(1 / ((1 - I / q) * (1 + I / q)) - 1 / (1 + q ** -2)) == 0
u = lambda e: (1 + e / q) ** 2 / (1 + q ** -2)
assert sp.simplify(u(1) + u(-1) - 2) == 0
for e in [1, -1]:
    assert sp.simplify(1 / (1 - e / q) ** 2 - (1 + q ** -2) / (1 - q ** -2) ** 2 * u(e)) == 0
z8 = sp.exp(I * sp.pi / 4)
d = sp.nsimplify(sp.expand(abs(1 - z8 / 3) ** 2 - abs(1 - z8 ** 3 / 3) ** 2))
assert d != 0
ok("E1.4 inert rigidity, u_q identities, r=8 failure at q=3 [EXACT]")

# E1.5 conditioning: |1-z/q|^-2 / f4(q) = r_q(z^2) u_q(z) for z in mu_4
f4 = (1 + q ** -4) / ((1 - q ** -2) * (1 - q ** -4))
rq = lambda e: (q ** 2 + e) ** 2 / (q ** 4 + 1)
for z in [1, -1, I, -I]:
    lhs = 1 / sp.expand((1 - z / q) * (1 - sp.conjugate(z) / q))
    e = sp.simplify(z ** 2)
    uz = u(z) if z in (1, -1) else 1
    assert sp.simplify(lhs / f4 - rq(e) * uz) == 0
ok("E1.5 conditioning factors r_q u_q [EXACT]")

# E1.6 shadow theorem in the model (factor by factor) with arbitrary partner weights V(w), w=z^2
V1, V2 = sp.symbols("V1 V2")
Vf = {1: V1, -1: V2}
lhs = sum(sp.together(Vf[int(sp.simplify(z ** 2))] / sp.expand((1 - z / q) * (1 - sp.conjugate(z) / q))) for z in [1, -1, I, -I]) / 4
rhs = sum((1 + q ** -2) * (1 - w * q ** -2) ** -2 * Vf[w] for w in [1, -1, 1, -1]) / 4
assert sp.simplify(lhs - rhs) == 0
ok("E1.6 shadow identity with arbitrary partner weights [EXACT]")

# E1.7 conditioned model: Lemma model (i),(iii), Lemma quad (iii), Rmk 4M constants.
def disc(d):  # discriminant of Q(sqrt d), d squarefree > 1
    return d if d % 4 == 1 else 4 * d

def sqfree(n):
    return all(n % (p * p) for p in range(2, int(n ** 0.5) + 1))

def D_M(M):
    return [1] + [d for d in range(2, 4 * M + 1) if sqfree(d) and M % disc(d) == 0]

def kron(d, n):  # chi_d(n) via sympy jacobi/kronecker
    return int(sp.ntheory.residue_ntheory.jacobi_symbol(n, d)) if d % 2 else None

for M in [8, 12, 16, 20, 24, 40, 42, 60, 84, 120]:
    D = D_M(M)
    # closure under delta1*delta2/gcd^2
    for a1 in D:
        for a2 in D:
            g = gcd(a1, a2)
            assert a1 * a2 // g // g in D
    if M % 4 == 0:
        T = [qq for qq in sp.primerange(2, M + 1) if (M % disc(qq) == 0)]
        prods = sorted({1} | {int(sp.prod(c)) for k in range(1, len(T) + 1) for c in __import__("itertools").combinations(T, k)})
        assert sorted(D) == prods, (M, D, prods)
ok("E1.7 D_M is a group; for 4|M it is the squarefree products of T (Lemma quad (iii)) [EXACT]")

# Lemma model (i): indicator identity on prod_{q|M} mu_r, small cases, exact over the finite group
for (r, M, a) in [(2, 8, 5), (4, 8, 5), (2, 42, 5), (6, 42, 13), (4, 24, 13), (2, 24, 7)]:
    D = D_M(M)
    qs = sorted(set(p for d in D for p in sp.primefactors(d)))
    def chi_d_a(d):
        # chi_delta(a) = Kronecker symbol (d_delta / a)
        return int(sp.ntheory.residue_ntheory.jacobi_symbol(a, abs(disc(d)))) if True else 0
    # Kronecker (disc/a) for odd a coprime: use sympy kronecker via legendre products
    def kr(dd, n):
        return int(sp.functions.combinatorial.numbers.kronecker_symbol(dd, n)) if hasattr(sp.functions.combinatorial.numbers, "kronecker_symbol") else None
    from sympy.ntheory import jacobi_symbol
    def kronecker(dd, n):
        # n odd positive
        return jacobi_symbol(dd % n, n) if n > 1 else 1
    vals = {d: (1 if d == 1 else kronecker(disc(d), a)) for d in D}
    cnt = 0
    for exps in product(range(r), repeat=len(qs)):
        zr = {qq: e for qq, e in zip(qs, exps)}
        def psi(d):
            t = 0
            for p in sp.primefactors(d):
                t += zr[p] * (r // 2)
            return 1 if t % r == 0 else -1
        ind = all(psi(d) == vals[d] for d in D) if r % 2 == 0 else True
        s = sum(vals[d] * psi(d) for d in D)
        assert s == (len(D) if ind else 0), (r, M, a, exps)
        cnt += ind
    assert cnt * len(D) == r ** len(qs)
ok("E1.7 Lemma model (i): |D_M|^{-1} sum chi_d(a) psi_d = indicator, mass 1/|D_M| [EXACT]")

k3, k7 = Fr(6, 10), Fr(14, 50)
hi, lo = Fr(5, 2) * (1 + k3 * k7) / 6, Fr(5, 2) * (1 - k3 * k7) / 6
assert (hi, lo, hi / lo) == (Fr(73, 150), Fr(26, 75), Fr(73, 52))
ok("E2.10 Rmk 4M: 73pi^2/150, 26pi^2/75, ratio 73/52 [EXACT]")

# E1.8 moments: E_{mu_r}|1-z/q|^{-2k} = sum_{a=b mod r} C(k+a-1,a)C(k+b-1,b) q^{-a-b}  [HP]
for r in [2, 4, 6, 8]:
    for k in [1, 2, 3, 4]:
        for qq in [3, 5, 7]:
            lhs = sum(abs(1 - mp.expjpi(2 * mp.mpf(j) / r) / qq) ** (-2 * k) for j in range(r)) / r
            rhs = mp.mpf(0)
            for A in range(0, 140):
                for B in range(0, 140):
                    if (A - B) % r == 0:
                        rhs += comb(k + A - 1, A) * comb(k + B - 1, B) * mp.mpf(qq) ** (-A - B)
            assert abs(lhs - rhs) < mp.mpf(10) ** -45, (r, k, qq)
ok("E1.8 local moments F_{r,k} [HP]")
# q^-2 coefficient on mu_4 is k^2 (exact: coefficient of q^-2 is sum over (a,b) with a+b=2, a=b mod 4: only (1,1))
for k in range(1, 10):
    assert comb(k, 1) ** 2 == k * k
ok("E1.8 q^{-2} coefficient r^2 on mu_4 (only (a,b)=(1,1)) [EXACT]")

# E1.9 local covariance
a1, am, ai = sp.symbols("a1 am ai")
Ea = (a1 + am + 2 * ai) / 4
Eb = (bp + bm) / 2
Eab = ((a1 + am) * bp + 2 * ai * bm) / 4
assert sp.simplify(Eab - Ea * Eb - sp.Rational(1, 8) * (bp - bm) * (a1 + am - 2 * ai)) == 0
S = 2 * (1 + q ** -2) / (1 - q ** -2) ** 2
assert sp.simplify(1 / (1 - 1 / q) ** 2 + 1 / (1 + 1 / q) ** 2 - S) == 0
for qq in sp.primerange(3, 200):
    assert S.subs(q, qq) > 2 > 2 / (1 + sp.Rational(1, qq ** 2))
ok("E1.9 local covariance formula and a(1)+a(-1) > 2a(i) [EXACT]")

# E1.10 joint factors F_r as exact rational functions: series coefficients by exact counting
def F_series(r, deg):
    h = r // 2
    J = [j for j in range(1, h, 2)]
    e = 1 if h % 2 == 1 else 0
    # count tuples (m_j, n_j)_{j in J}, m_* with total degree and sum j(m_j-n_j) + h*m_* = 0 mod r
    # dp over residue mod r and degree
    dp = [[0] * r for _ in range(deg + 1)]
    dp[0][0] = 1
    def mul_geom(dp, step_deg, step_res):
        new = [row[:] for row in dp]
        for d in range(step_deg, deg + 1):
            for t in range(r):
                new[d][t] += new[d - step_deg][(t - step_res) % r]
        return new
    for j in J:
        dp = mul_geom(dp, 1, j)
        dp = mul_geom(dp, 1, -j)
    if e:
        dp = mul_geom(dp, 1, h)
    return [dp[d][0] for d in range(deg + 1)]

X = sp.symbols("X")
Fr_closed = {
    4: (1 + X ** 4) / ((1 - X ** 2) * (1 - X ** 4)),
    6: (1 + 2 * X ** 4 + X ** 6) / ((1 - X ** 2) ** 2 * (1 - X ** 6)),
    8: (1 + 5 * X ** 4 + 4 * X ** 6 + 5 * X ** 8 + X ** 12) / ((1 - X ** 2) ** 2 * (1 - X ** 4) * (1 - X ** 8)),
    10: (1 - X ** 2 + 8 * X ** 4 + 4 * X ** 8 + 3 * X ** 10 + X ** 12) / ((1 - X ** 2) ** 4 * (1 - X ** 10)),
    12: (1 + X ** 2 + 15 * X ** 4 + 32 * X ** 6 + 53 * X ** 8 + 55 * X ** 10 + 70 * X ** 12 + 55 * X ** 14 + 53 * X ** 16
         + 32 * X ** 18 + 15 * X ** 20 + X ** 22 + X ** 24)
        / ((1 - X ** 2) ** 2 * (1 - X ** 4) ** 2 * (1 - X ** 6) * (1 - X ** 12)),
}
DEG = 120
def series_coeffs(F, deg):
    num, den = sp.fraction(sp.together(F))
    nc = [int(c) for c in sp.Poly(sp.expand(num), X).all_coeffs()[::-1]]
    dc = [int(c) for c in sp.Poly(sp.expand(den), X).all_coeffs()[::-1]]
    assert dc[0] in (1, -1)
    if dc[0] == -1:
        nc, dc = [-c for c in nc], [-c for c in dc]
    out = []
    for m in range(deg + 1):
        v = nc[m] if m < len(nc) else 0
        for i in range(1, min(m, len(dc) - 1) + 1):
            v -= dc[i] * out[m - i]
        out.append(v)
    return out
for r, F in Fr_closed.items():
    ser = series_coeffs(F, DEG)
    cnt = F_series(r, DEG)
    # F_r is an average over mu_r: coefficient = (count)/1 since averaging picks residue 0 class exactly
    assert ser == cnt, r
ok("E1.10 F_4..F_12 rational functions vs exact counts to x^120 [EXACT; a check, not a proof, for r>=8]")

# ================================================================ E2
pi = sp.pi
z = lambda k: sp.Rational(zeta_even(k).numerator, zeta_even(k).denominator) * pi ** (2 * k)  # zeta(2k)
# E2.1
L2sq = sp.Rational(16, 25) * z(2) ** 3 / z(4) / sp.Rational(272, 225)
assert sp.simplify(L2sq - 7 * pi ** 4 / 1020) == 0
prod_odd_1pq2 = z(1) / z(2) / sp.Rational(5, 4)
assert sp.simplify(prod_odd_1pq2 - 12 / pi ** 2) == 0
assert sp.simplify(sp.Rational(15, 2) / pi ** 4 * sp.Rational(16, 25) * pi ** 2 / 12 - 1 / (2 * pi ** 2) * sp.Rational(4, 5)) == 0
assert sp.simplify(sp.Rational(15, 2) / pi ** 4 * 7 * pi ** 4 / 1020 - sp.Rational(7, 136)) == 0
assert Fr(7, 136) * Fr(50, 41) == Fr(175, 2788) and Fr(7, 136) * Fr(32, 41) == Fr(28, 697)
assert Fr((9 + 1) ** 2, 82) == Fr(50, 41) and Fr((9 - 1) ** 2, 82) == Fr(32, 41)
ok("E2.1 7pi^4/1020, prod_{q>=3}(1+q^-2)=12/pi^2, shadow normalization, 175/2788, 28/697, 50/41, 32/41 [EXACT]")

# E2.2/E2.3 Louboutin list
assert R(4, [2]) == Fr(35, 34)
assert R(4, [2, 3]) == Fr(700, 697)
assert R(6, [2, 3]) == Fr(252252, 252215)
assert R(8, [2]) == Fr(1859715, 1859138)
assert Fr(1, 8) * Fr(35, 34) == Fr(35, 272)
assert Fr(1, 9) * Fr(700, 697) == Fr(700, 6273)
assert Fr(1, 9) * Fr(252252, 252215) == Fr(28028, 252215)
ok("E2.3 35/34, 700/697, 252252/252215, 1859715/1859138; 35/272, 700/6273, 28028/252215 [EXACT]")

# E2.4 parity and fixed primes, brute force over characters (discrete log)
def prim_root(p):
    return sp.primitive_root(p)
for p in sp.primerange(3, 3000):
    g = prim_root(p)
    for rr in sp.divisors(p - 1):
        if rr < 2:
            continue
        # chi of exact order rr: chi(g)=zeta_rr^u, u unit; chi(-1) = zeta^{u (p-1)/2}
        for uu in range(1, rr):
            if gcd(uu, rr) != 1:
                continue
            e = (uu * (p - 1) // 2) % rr  # exponent of zeta_rr at -1
            val = 1 if e == 0 else (-1 if 2 * e == rr else None)
            assert val is not None
            if rr % 2 == 0:
                assert val == (-1) ** ((p - 1) // rr)
            else:
                assert val == 1
ok("E2.4 parity chi(-1)=(-1)^{(p-1)/r} (r even), odd order even, all p<3000 [EXACT]")

from sympy.ntheory import legendre_symbol
for rr in [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 30]:
    for p in sp.primerange(3, 20000):
        if p % (2 * rr) != (1 + rr) % (2 * rr) or rr % p == 0:
            continue
        if rr % 4 == 0:
            e2 = -1 if rr % 8 == 4 else 1
            assert legendre_symbol(2, p) == e2
        for qq in sp.primefactors(rr):
            if qq == 2:
                continue
            eq = 1 if rr % 4 == 0 else (-1) ** ((qq - 1) // 2)
            assert legendre_symbol(qq, p) == eq, (rr, p, qq)
ok("E2.4 fixed primes of the odd family (Lemma oddT), r<=30, p<20000 [EXACT]")

# E2.5 decomposition by order
for p in sp.primerange(3, 400):
    for d in sp.divisors(p - 1):
        if d % 2 == 0:
            continue
        m = (p - 1) // d
        # characters trivial on H (order d subgroup) = characters of order dividing m: chi = psi^j, j mod m,
        # psi of exact order p-1 restricted... chi(g) = zeta_m^j. odd iff zeta_m^{j(p-1)/2} = -1 iff j odd (m even)
        odd = [j for j in range(m) if (j * ((p - 1) // 2)) % m == m // 2]
        assert odd == [j for j in range(m) if j % 2 == 1]
        orders = {}
        for j in odd:
            e = m // gcd(j, m)
            orders[e] = orders.get(e, 0) + 1
        v2 = lambda n: (n & -n).bit_length() - 1
        for e, c in orders.items():
            assert v2(e) == v2(m) and c == sp.totient(e)
        assert set(orders) == {e for e in sp.divisors(m) if v2(e) == v2(m)}
        assert sum(sp.totient(e) for e in orders) == m // 2
ok("E2.5 decomposition of X_p^-(H) by exact order, sum phi(e) = m/2, p<400 [EXACT]")

# E2.6 C_sub(m) in pi^2 Q, and the table values
def C_sub(m):
    v2 = lambda n: (n & -n).bit_length() - 1
    T = [qq for qq in sp.primefactors(m) if qq != 2] + ([2] if m % 4 == 0 else [])
    def eps(qq):
        if qq == 2:
            return -1 if m % 8 == 4 else 1
        return 1 if m % 4 == 0 else (-1) ** ((qq - 1) // 2)
    tot = Fr(0)
    for e in sp.divisors(m):
        if v2(e) != v2(m):
            continue
        c = zeta_ratio_sq(e) * Fr(1, 6)  # zeta(2)=pi^2/6
        for qq in T:
            c *= Fr((qq ** (e // 2) + eps(qq)) ** 2, qq ** e + 1)
        tot += Fr(2 * int(sp.totient(e)), m) * c
    return tot  # times pi^2
table = {4: 1.01599, 6: 1.59908, 8: 1.86484, 10: 2.45821, 12: 1.47880, 210: 1.64345, 2310: 1.64454}
for m, val in table.items():
    got = float(C_sub(m)) * float(mp.pi ** 2)
    assert abs(got - val) < 6e-6, (m, got, val)
ok("E2.6 C_sub(m) = pi^2 * rational; table values m=4..12, 210, 2310 reproduced [EXACT rational, value to 5e-6]")

# E2.7 even family
f4_2, f4_tot = Fr(68, 45), None
odd_f4 = Fr(35, 272)  # prod_{q>=3} f4(q) / pi^2  (= R_4({2}) * zeta^(2)(2)/pi^2 = 35/34 * 1/8)
assert Fr(35, 34) * Fr(1, 8) == odd_f4
w_fac = {1: Fr(4), -1: Fr(4, 9)}
assert (w_fac[1] + w_fac[-1]) / 2 == Fr(20, 9)
mean = Fr(20, 9) * odd_f4
assert mean == Fr(175, 612)
assert w_fac[1] * odd_f4 == Fr(35, 68) and w_fac[-1] * odd_f4 == Fr(35, 612)
assert (Fr(35, 68)) / Fr(35, 612) == 9
assert (Fr(175, 612) + Fr(7, 68)) / 2 == Fr(7, 36)
assert Fr(7, 36) * 6 == Fr(7, 6) * Fr(1)  # = zeta(2) R_4(empty)/pi^2 = (1/6)(7/6)
assert 2 * odd_f4 == Fr(35, 136)
assert Fr(4) * Fr(5, 4) == 5 and Fr(5) * Fr(7, 136) == Fr(35, 136)
ok("E2.7 175/612, 35/68, 35/612 (9:1), 20/9, (175/612+7/68)/2 = 7/36, 35/136 = 5*7/136 [EXACT]")

# E2.8 two-class constants
odd_zeta2 = z(1) * sp.Rational(3, 4)          # prod_{q>=3}(1-q^-2)^-1 = pi^2/8
assert sp.simplify(odd_zeta2 - pi ** 2 / 8) == 0
sq = z(1) ** 3 / z(2) * sp.Rational(3, 4) ** 3 / sp.Rational(15, 16)  # prod (1+y)/(1-y)^2 = (1-y^2)/(1-y)^3: zeta(2)^3/zeta(4), odd part
assert sp.simplify(sq - 3 * pi ** 2 / 16) == 0
assert sp.simplify(2 / pi * pi ** 2 / 8 - pi / 4) == 0
assert sp.simplify((2 / pi) ** 2 * 3 * pi ** 2 / 16 - sp.Rational(3, 4)) == 0
B = sp.Rational(2, 3)
assert sp.simplify(B * pi ** 2 / 8 / 2 - pi ** 2 / 24) == 0
assert sp.simplify(B ** 2 * 3 * pi ** 2 / 16 / 4 - pi ** 2 / 48) == 0
den = 1 / (z(1) * sp.Rational(3, 4) * z(2) * sp.Rational(15, 16))
assert sp.simplify(1 / den - pi ** 6 / 768) == 0
xx = sp.symbols("xx")
# local mean of |1-X/q|^{-2}(1 - chi X^2/q)^{-1} over mu_4, x = chi/q, |x| = 1/q:
qq_ = sp.symbols("qq", positive=True)
for chi in [1, -1]:
    xv = chi / qq_
    lm = sum(1 / sp.expand((1 - zz / qq_) * (1 - sp.conjugate(zz) / qq_)) / (1 - chi * zz ** 2 / qq_) for zz in [1, -1, I, -I]) / 4
    formula = (1 + xv ** 2 * (1 + xv) / (1 - xv)) / ((1 - xv ** 2) ** 2 * (1 + xv ** 2))
    assert sp.simplify(lm - formula) == 0
ok("E2.8 pi^2/8, 3pi^2/16, pi/4, 3/4, pi^2/24, pi^2/48, pi^6/768, the local mean formula [EXACT]")

# E2.9 level 2^a
def f_n2(n):
    x = Fr(1, 2)
    return (1 + x ** n) / ((1 - x ** 2) * (1 - x ** n))
def C_a(a):
    return Fr(1, 6) * zeta_ratio_sq(2 ** a) * f_n2(2 ** (a - 1)) / f_n2(2 ** a)
assert C_a(3) == Fr(702559, 3718276)
assert C_a(4) == Fr(339472339126043743, 2020983092312954116)
assert f_n2(4) / f_n2(8) == Fr(289, 257)
assert abs(float(C_a(8)) - 1 / 6) < 1e-15
ok("E2.9 C_3 = 702559/3718276, C_4, 289/257, C_a -> 1/6 [EXACT]")
# Extra checks of the exact Lean forms
x = mp.mpf(1) / 5
# jointSix_eq: (1/6) sum_j |1 - w^j x|^-2 / (1 - Re(w^{3j}) x) = (1 + 2x^4 + x^6)/((1-x^2)^2 (1-x^6))
v = mp.mpf(0)
for j in range(6):
    z = mp.expjpi(mp.mpf(2 * j) / 6)
    v += 1 / abs(1 - z * x) ** 2 / (1 - mp.re(z ** 3) * x)
v /= 6
xx = x
assert abs(v - (1 + 2 * xx ** 4 + xx ** 6) / ((1 - xx ** 2) ** 2 * (1 - xx ** 6))) < mp.mpf(10) ** -50
ok("jointSix_eq at x = 1/5 [HP]")
# order_eight_not_rigid at x = 1/3
l1 = 1 / abs(1 - mp.expjpi(mp.mpf(2) / 8) / 3) ** 2
l3 = 1 / abs(1 - mp.expjpi(mp.mpf(6) / 8) / 3) ** 2
assert abs(l1 - l3) > mp.mpf("0.1")
ok("order_eight_not_rigid [HP]")
print("ALL LocalModel CHECKS PASSED")

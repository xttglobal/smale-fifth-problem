#!/usr/bin/env python3
"""Numerical check of the inequalities used in Part IV of the paper (the explicit running time).

Every inequality there is stated for all real s >= 3 and proved in Part IV by an elementary argument; this
script evaluates each one on a dense grid of real s in [3, 10^8] (floating point, so numerical corroboration
only) and runs controls that must fail. For inequalities that also involve Pi (the natural log of the D5 box
bound) the slack is increasing in Pi, so they are checked at the least admissible value Pi = 10^19 s; the final
sum is increasing in Pi and is checked at the largest, Pi = 10^15 s^19.
Exit status 0 iff every check passes and every control fails.
"""
import math, sys

LN2 = math.log(2.0)
L2E = 1.4427                       # > log2(e) = 1.442695...
lg = math.log2

def lse2(*xs):                     # log2(sum 2^x)
    m = max(xs)
    return m + lg(sum(2.0 ** (x - m) for x in xs))

def grid():
    s = 3.0
    while s <= 1e8:
        yield s
        s *= 1.0005
    for s in range(3, 2000):
        yield float(s)

def Pi_formula(s, delta, H, logf=math.log):
    """Lemma 2.8: Pi = L0 + L2 + 30 delta^3 (logf = log, or an upper approximation of it)."""
    L0 = 3e7 * delta ** 31 * (logf(9) + (5 * delta + 4) * logf(delta) + H)
    L1 = s * (2 * delta * (L0 + logf(30 * delta ** 3 + 1)) + H + logf(s))
    L2 = 4 * delta * L1
    return L0 + L2 + 30 * delta ** 3

def log_up(t):                     # the computable over-approximation of section 0.3, upper bound for it
    return 1.000005 * math.log(t) + 0.0007

checks = {}
def chk(name, ok):
    checks.setdefault(name, True)
    if not ok:
        checks[name] = False

for s in grid():
    dl = math.sqrt(2 * s)          # delta, d <= sqrt(2s)
    # section 0.2 facts
    chk("F1 sqrt(2s)+1 <= 1.15 s", dl + 1 <= 1.15 * s)
    chk("F1 (sqrt(2s)+1)^2 <= 4 s", (dl + 1) ** 2 <= 4 * s)
    chk("F1 sqrt(2s) <= 0.8165 s", dl <= 0.8165 * s)
    chk("F2 log2 s <= 0.53 s", lg(s) <= 0.53 * s)
    chk("F2 sqrt(s) <= s/sqrt(3)", math.sqrt(s) <= s / math.sqrt(3) + 1e-12)
    r = 2 * dl
    chk("F3 r log2 r <= 4 s (r = 2 sqrt(2s))", r * lg(r) <= 4 * s)
    chk("F4 s + 2 sqrt(2s) <= 3 s", s + 2 * dl <= 3 * s)
    p1 = 2 * dl * (math.log(2 * dl) + math.log(dl + 1) + math.log(dl) + 3 * s)
    chk("F5 p1 <= 13.7 s^1.5 <= 20 s^1.5", p1 <= 13.7 * s ** 1.5)
    # section 0.3: Pi
    Pm = Pi_formula(s, dl, 3 * s)
    chk("F6 Pi_max <= 2.06e14 s^18.5 <= 1.19e14 s^19", Pm <= 2.06e14 * s ** 18.5)
    s_up = 1.0008 * s
    Pu = Pi_formula(s_up, math.sqrt(2 * s), 1.000005 * 3 * s + 0.0007, logf=log_up)
    Phat = 1.0003 * Pu + 0.7
    chk("F6 Pihat <= 1e15 s^19", Phat <= 1e15 * s ** 19)
    chk("F6 Pi_min = 32 s L0(2,0) >= 1e19 s",
        32 * s * 3e7 * 2 ** 31 * (math.log(9) + 14 * math.log(2)) >= 1e19 * s)

    # D1
    cnt1 = s * (1.585 + 3 * dl + L2E * s)
    e1 = cnt1 + lg(89) + 4 * lg(s) + 4 * lg(123 * s ** 3)
    chk("D1 <= 12 s^2", e1 <= 12 * s ** 2)
    chk("D1 remainder bits <= 11 s", 2 + lg(4 * s) + 2 * (L2E * s + 3 * dl) <= 11 * s)
    chk("D0 storage 1443s+1000+20s^2 <= 700 s^2", 1443 * s + 1000 + 20 * s ** 2 <= 700 * s ** 2)
    chk("D0 set-up <= 21 s", lg(1010 * s) + 4 * lg(700 * s ** 2) <= 21 * s)
    chk("D5 set-up (Pi^+, X) <= 24 s", lg(7200) + 4 * lg(5000 * s + 1e4) <= 24 * s)
    # D2
    e2 = (2.322 + 4.3281 * s) + lg(3 * s) + 4 * lg(128 * s ** 3)
    chk("D2 Horner bits <= 6 s^2", lg(1.15 * s) + 1.15 * s + L2E * 3 * s * 1.15 * s <= 6 * s ** 2)
    chk("D2 <= 22 s", e2 <= 22 * s)
    # D3
    G = math.log(1.15 * s) + 3 * s + dl * (20 * s ** 1.5 + LN2)
    cb = lg(5) + L2E * G
    ops3 = lse2(4 * s + lg(78 * s ** 2), L2E * 20 * s ** 1.5 + 2.33 + lg(9 * s),
                lg(4 * s) + lse2(lg(8 * s), cb + lg(3 * s)))
    e3 = ops3 + 4 * lg(700 * s ** 3.5)
    chk("D3 storage terms <= 700 s^3.5", 14.2 * s ** 2 * 31.2 * s ** 1.5 + 393 * s ** 3 <= 700 * s ** 3.5)
    chk("D3 G <= 29.7 s^2", G <= 29.7 * s ** 2)
    chk("D3 <= 51 s^2", e3 <= 51 * s ** 2)
    # D5, delta = 1
    chk("D5lin <= 20 s", lg(22 * s) + 4 * lg(126 * s ** 3) <= 20 * s)
    # Pi-dependent steps, at Pi = 1e19 s (slack increases with Pi)
    P = 1e19 * s
    cnt5 = (4 * dl + 4) * (L2E * P + 1.585)
    chk("D5 count <= 11.6 sqrt(s) Pi", cnt5 <= 11.6 * math.sqrt(s) * P)
    chk("D5 bits <= 4.11 sqrt(s) Pi", L2E * (2 * dl * P + 3 * s) + (2 * dl + 2) * lg(dl + 1) + 4 * s + 1
        <= 4.11 * math.sqrt(s) * P)
    e5 = 11.6 * math.sqrt(s) * P + 4 * s + 8 + 3 * lg(s) + 4 * lg(110 * s ** 2.5 * P)
    chk("D5 <= 6.8 s Pi", e5 <= 6.8 * s * P)
    # D6 bookkeeping
    cbk = 1 + 3 * lg(3) + 3 * (1.585 * dl + L2E * P)
    ebk = lse2(cbk + lg(13.01 * P), 1 + 4 * s + lg(40 * s)) + 4 * lg(87 * s ** 2 * P)
    chk("D6bk <= 4.33 Pi", ebk <= 4.33 * P)
    rho = 2 * dl * math.log(2 * dl) + 2 * dl * P
    chk("D6 R bits: 1.4427 rho + 4s <= 3 s Pi", L2E * rho + 4 * s <= 3 * s * P)
    # D6 n = 1
    logu = LN2 + 1.1 * dl + 3 * P + dl * rho
    chk("D6n1 log|u| <= 5.01 s Pi", logu <= 5.01 * s * P)
    chk("D6n1 A bits <= 10.6 s^1.5 Pi", L2E * (math.log(dl + 1) + P + dl * 5.01 * s * P) + 1 <= 10.6 * s ** 1.5 * P)
    c61 = (LN2 + 2 * P + (dl + 1) * rho) / LN2
    chk("D6n1 count <= 9.093 s Pi", c61 <= 9.093 * s * P)
    e61 = c61 + lg(40 * s * P + 30 * s) + 4 * lg(128 * s ** 2.5 * P)
    chk("D6n1 <= 9.1 s Pi", e61 <= 9.1 * s * P)
    # D6 split
    c62 = 2 + 2 * L2E * rho
    chk("D6sp count <= 4.73 s Pi", c62 <= 4.73 * s * P)
    logu2 = rho + 1.1 * dl + P + LN2
    chk("D6sp log|A(u,v)| <= 5.2 s Pi", math.log(dl + 1) + P + dl * logu2 <= 5.2 * s * P)
    e62 = c62 + lg(20 * s) + 4 * lg(90 * s ** 2 * P)
    chk("D6sp <= 4.8 s Pi", e62 <= 4.8 * s * P)
    # total, at Pi = 1e15 s^19 (largest)
    PM = 1e15 * s ** 19
    tot = lse2(21 * s, 12 * s ** 2, lg(0.8165 * s) + lse2(22 * s, 51 * s ** 2, 20 * s, 24 * s, 6.8 * s * PM, 4.33 * PM, 261 * s * PM))
    chk("TOTAL <= 2.7e17 s^20", tot <= 2.7e17 * s ** 20)
    chk("TOTAL <= P(s) = 1e18 s^20", tot <= 1e18 * s ** 20)
    # D6 non-split under section 0.1 taken literally (section 8)
    bo = 129 * s ** 2.5 * P
    chk("D6ns literal: 260 s Pi + 73 + 4 log2 beta_o <= 261 s Pi", 260 * s * P + 73 + 4 * lg(bo) <= 261 * s * P)
    # D4 (section 3a): B-bar(s) = (2s)^(2^419) (4.33 s + 3.02); the s-dependent prefactors
    chk("D4 log2(1+e^{3s}) + 1 <= 4.3281 s + 1.01", 3 * s / LN2 + lg(1 + math.exp(-3 * s)) + 1 <= 4.3281 * s + 1.01)
    chk("D4 4.33 s + 3.02 <= 5.34 s", 4.33 * s + 3.02 <= 5.34 * s)
    chk("D4 sqrt(2s) + 1 <= 1.15 s and 2d^2+4d+1 <= 8 s", dl + 1 <= 1.15 * s and 2 * dl * dl + 4 * dl + 1 <= 8 * s)
    chk("D4 1.2 * 5.34 <= 6.5", 1.2 * 5.34 <= 6.5)

# ---- exact checks at s = 3 (floating point is degenerate at 2^420) ----
from fractions import Fraction as Fr
# rational bracket for log2 3: 2^15849 < 3^10000 < 2^15850
assert 2 ** 15849 < 3 ** 10000 < 2 ** 15850
l3_lo, l3_hi = Fr(15849, 10000), Fr(15850, 10000)
# log2 6.6 < 2.73: 66^100 < 2^273 * 10^100
assert 66 ** 100 < 2 ** 273 * 10 ** 100
T = 2 ** 420
# FINAL at s = 3: log2(1e18*3^20 + 1) <= 60 + 20 log2 3 <= 2^420 log2 3
chk("FINAL exact s=3: 10^18 3^20 + 1 <= 2^60 3^20", 10 ** 18 * 3 ** 20 + 1 <= 2 ** 60 * 3 ** 20)
chk("FINAL exact s=3: 60 + 20 log2 3 <= 2^420 log2 3", 60 + 20 * l3_hi <= T * l3_lo)
chk("FINAL margin increasing: d/dx (2^420 x - 20 x) > 0", T - 20 > 0)
# D4 at s = 3: log2 6.6 + 2 log2 3 + 2^419 (1 + log2 3) <= 2^420 log2 3 - 1
lhs = Fr(273, 100) + 2 * l3_hi + (T // 2) * (1 + l3_hi)
rhs = T * l3_lo - 1
chk("D4 exact s=3: log2 E4total <= 2^420 log2 3 - 1", lhs <= rhs)
chk("D4 margin increasing: 2^419 - 2 > 0", T // 2 - 2 > 0)
# D4 absorption at s = 3, log domain: log2(4 log2 Bbar + 5s + 19 + 5 log2 s) <= log2(0.05 s) + log2 Bbar,
# with log2 Bbar >= 2^419 log2 6 >= 2^419 and log2 log2 Bbar <= log2(2^419 * 3 + 5) < 421
chk("D4 absorption exact s=3", Fr(422) <= Fr(T // 2) + Fr(-3)) 
D4_control = Fr(273, 100) + 2 * l3_lo + (T // 2) * (1 + l3_lo) <= (T // 2) * l3_lo  # must fail

# controls that must fail
controls = {
    "control (exact): D4 with 2^419 log2 s in place of 2^420 log2 s - 1": D4_control,
    "control: P(3)+1 <= 3^20": 1e18 * 3 ** 20 + 1 <= 3.0 ** 20,
    "control: Pi_max(3) <= 1e12 * 3^19": Pi_formula(3, math.sqrt(6), 9) <= 1e12 * 3 ** 19,
    "control: D1 exponent <= 4 s^2 at s = 3": 3 * (1.585 + 3 * math.sqrt(6) + L2E * 3) + lg(38) + 3 * lg(3)
        + 4 * lg(123 * 27) <= 36,
    "control: D6 n=1 exponent <= 6 s Pi at s = 3, Pi = 3e19": (LN2 + 2 * 3e19 + (math.sqrt(6) + 1) * (2 * math.sqrt(6) * math.log(2 * math.sqrt(6)) + 2 * math.sqrt(6) * 3e19)) / LN2 <= 6 * 3 * 3e19,
}
ok = True
for k, v in checks.items():
    print(("PASS " if v else "FAIL ") + k)
    ok &= v
for k, v in controls.items():
    print(("control fails as required: " if not v else "CONTROL DID NOT FAIL: ") + k)
    ok &= not v
print("Pi_max(3) =", "%.4g" % Pi_formula(3, math.sqrt(6), 9), " 10^15*3^19 =", "%.4g" % (1e15 * 3 ** 19))
print("ALL OK" if ok else "SOMETHING FAILED")
sys.exit(0 if ok else 1)

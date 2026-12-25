"""Exact rational computation of the constants of a box of biases: target t, star zone L1, triple zone s1.
zones.py P1 P2 hnum hden   (P1,P2 integers, bias in [P1,P2]/2^40).  Prints integers for check.cpp.
Inequalities (2),(3) of Signed.md are squared, so only rational arithmetic is used."""
import sys
from fractions import Fraction as F
S = 1 << 40
def target(P1, P2):
    f = lambda P: P * S * S - (S - P) ** 3          # sign of p - q^3
    lo, hi = 0, S
    while hi - lo > 1:
        m = (lo + hi) // 2
        if f(m) >= 0: hi = m
        else: lo = m
    if P2 <= hi: return F(P2, S)
    if P1 >= hi: return F((S - P1) ** 3, S ** 3)
    return F(hi, S)                                   # p* lies in the box, p* <= hi/S
def zones(P1, P2, h):
    p1, p2 = F(P1, S), min(F(P2, S), F(1, 3))
    q1, q2 = 1 - p1, 1 - p2; b1, b2 = p1 / q1, p2 / q2
    C, D = 1 + b2 * (1 - b2) / 2, b2 * (1 + b2) / 2   # both increase on b<=1/2
    # star: U <= Ub(L) = max(0, b2 L + min(0, q1^2-b1));  Ub(L)/L increases with L
    e = min(F(0), q1 * q1 - b1); Ub = lambda L: max(F(0), b2 * L + e)
    d = F(1, 2048); A = F(0)
    while A < F(1, 2):
        B = A + d; gap = h - C * Ub(B) - F(1, 10**6)
        if gap <= 0 or gap ** 2 <= D * D * (1 - A) * Ub(B) / B * (1 - Ub(A)): break
        A = B
    L1 = A
    # triple
    m = b1 * p1 + p1 - F(1, 3); vb = b2 * (1 - b2)
    pst2 = P2 * S * S <= (S - P2) ** 3
    if pst2: V = lambda u: min(F(1), max(F(0), (q2 / p2) * (u - 1) + 1 / (q2 * q2)))
    else:    V = lambda u: min(F(1), (q1 / p1) * u)
    def ok(s):
        if m <= 0: return False
        hh = m * m / (m * m + s * vb); um = q1 * s / (q1 * s + p1); N = 400
        for i in range(N):
            ua, ub = um * i / N, um * (i + 1) / N; v = V(ub)
            if v > F(1, 2): return False
            gap = hh - C * v - F(1, 10**6)
            if gap <= 0 or gap ** 2 <= D * D * (1 - ua) * v / ub * (1 - V(ua)): return False
        return True
    lo, hi = 0, 512
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(F(mid, 2048)): lo = mid
        else: hi = mid
    return L1, F(lo, 2048)
if __name__ == "__main__":
    P1, P2 = int(sys.argv[1]), int(sys.argv[2]); h = F(int(sys.argv[3]), int(sys.argv[4]))
    t = target(P1, P2); L1, s1 = zones(P1, P2, h); T = 1 << 30
    print(-((-t.numerator * T) // t.denominator), int(L1 * T), int(s1 * T))

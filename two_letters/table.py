#!/usr/bin/env python3
"""Finite check for two letters and all exponents from 3+ to below 4. See Section 9 of the paper. Exact fractions, no other input."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import floor

K = 13                                   # W_k and a_k are exact for k <= K; the index K+1 stands for every k > K
SCALE = 10**12
def up(x): return Fr(-((-x*SCALE)//1), SCALE)
def dn(x): return Fr((x*SCALE)//1, SCALE)
TRI = [1, 2, 4, 7]                       # words of length m after one letter without aaaa
while len(TRI) < 60: TRI.append(sum(TRI[-3:]))

@lru_cache(None)
def firsts(s, m, prev):
    """How many first periods X = s.x with |x| = m are possible after the letter prev."""
    if m > 7: return TRI[m] if prev is None else TRI[m-1]
    r = 0
    for b in range(2**m):
        X = s + ''.join('01'[b >> i & 1] for i in range(m)); n = len(X)
        if X[-1] == prev or '0000' in X*3 or '1111' in X*3: continue
        if any(n % u == 0 and X == X[:u]*(n//u) for u in range(1, n)): continue
        r += 1
    return r

class Class:
    def __init__(self, eps):
        self.c = lambda p: 2*p + floor(eps*p) + 1
        self.W = [self.count('0', k) for k in range(K+1)]
        self.a = [None] + [Fr(self.count('00', k-1), self.W[k]) for k in range(1, K+1)]
        self.growth()
    def bad_end(self, w):
        return any(w[len(w)-self.c(p):] == w[len(w)-self.c(p)-p:len(w)-p]
                   for p in range(1, len(w)) if p + self.c(p) <= len(w))
    def good(self, w): return not any(self.bad_end(w[:i]) for i in range(1, len(w)+1))
    def count(self, h, k):
        level = [h] if self.good(h) else []
        for _ in range(k): level = [w+x for w in level for x in '01' if not self.bad_end(w+x)]
        return len(level)

    # ---- upper bounds for shares; k <= K exact, k = K+1 the supremum over all k > K
    def sup(self, k, n, f, key):
        if k <= K: return f(k)
        if key not in self.memo: self.memo[key] = max(f(j) for j in range(K+1, K+n+3))
        return self.memo[key]
    def _ratio(self, k, n):              # W_(k-n) / W_k
        if k < n: return Fr(0)
        t = max(0, min(n, k-K)); return self.lam**t * Fr(self.W[k-n], self.W[k-t]) if k-t <= K else self.lam**n
    def ratio(self, k, n): return self.sup(k, n, lambda j: self._ratio(j, n), ('r', n))
    def _same(self, i): return self.a[i] if i <= K else 1-self.bl      # share of the repeated letter
    def _diff(self, i): return 1-self.a[i] if i <= K else self.bh
    def last(self, k, n, same):          # a lost word of n letters, by its last two letters
        g = self._same if same else self._diff
        return self.sup(k, n, lambda j: g(j-n+1)*self._ratio(j, n-1) if j >= n else Fr(0), ('l', n, same))
    def full(self, k, n):                # a lost word of n letters whose next periodic letter is dead (a = 2)
        def f(j):
            if j <= n: return self._ratio(j, n)
            return max(self._same(j-n), self._diff(j-n))*self._ratio(j, n)
        return self.sup(k, n, f, ('f', n))
    def one(self, k):                    # visible period 1 with one match and two letters missing
        f = lambda j: Fr(0) if j < 2 else Fr(1, self.W[2]) if j == 2 else self._diff(j-2)*self._ratio(j, 2)
        return self.sup(k, 3, f, 'one')
    def low(self, k, n):                 # lower bound of W_(k-n) / W_k
        def f(j):
            t = max(0, min(n, j-K)); return self.rho**t * (Fr(self.W[j-n], self.W[j-t]) if j-t <= K else 1)
        return f(k) if k <= K else min(f(j) for j in range(K+1, K+n+2))

    def loss(self, h, k):
        """Lemma 3: upper bound of 1 - F_k(h)/W_k"""
        n = len(h); v = Fr(1, 10**5)
        for P in range(1, n):
            d = 0
            while d < n-P and h[n-1-d] == h[n-1-d-P]: d += 1
            if d == 0: continue
            e = self.c(P)-d; assert e >= 1
            if P == 1 and d == 1: v += self.one(k); continue
            w = h
            for _ in range(e): w += w[-P]
            v += self.last(k, e, w[-1] == w[-2])
        for a in range(2, n+1):
            for m in range(24):
                f = firsts(h[n-a:], m, h[n-a-1] if a < n else None)
                if f: v += f*(self.full if a == 2 else self.ratio)(k, m+self.c(a+m))
        return v
    def lower(self, h, k):
        assert self.good(h); return Fr(1) if k == 0 else 1-self.loss(h, k)

    def growth(self):
        """Lemma 2: a box rho <= W_(k-1)/W_k <= lam, bl <= b_k <= bh that reproduces itself"""
        r = [Fr(self.W[k-1], self.W[k]) for k in range(K-6, K+1)]; b = [1-self.a[k] for k in range(K-6, K+1)]
        box = [up(max(r)), dn(min(r)), up(max(b)), dn(min(b))]
        for it in range(400):
            self.lam, self.rho, self.bh, self.bl = box; self.memo = {}; k = K+1; top = max(self.lam, max(r))
            haa, hab = (max(self.loss(h, i) for i in (K, k)) for h in ('00', '01'))
            laa = min(self.low(i, 2) for i in (K, k))*self.bl - top**3*max(self.loss('0001', i) for i in range(K-3, k+1))
            lab = Fr(0)
            if self.c(2) == 5: lab = max(lab, min(self.low(i, 5) for i in (K, k))*(1-max(self.bh, *b)) - top**6*max(self.loss('0101011', i) for i in range(K-6, k+1)))
            lam = max(box[0], up(1/(2-haa-hab))); rho = min(box[1], dn(1/(2-laa-lab)))
            new = [lam, rho, max(box[2], up(lam*(1-lab))), min(box[3], dn(rho*(1-hab)))]
            if new == box: return
            box = new
        raise SystemExit('no box')

    def shorter(self):
        """max(a_i, b_i) W_i <= min(a_(i+1), b_(i+1)) W_(i+1): a longer lost word costs less, whatever its last two letters are"""
        hi = lambda i: max(self.a[i], 1-self.a[i]); lo = lambda i: min(self.a[i], 1-self.a[i]); box = min(self.bl, 1-self.bh)
        return (all(hi(i)*self.W[i] <= lo(i+1)*self.W[i+1] for i in range(1, K)) and hi(K)*self.lam < box
                and self.lam*max(self.bh, 1-self.bl) < box)

    def fee(self, N, k, m0):             # words with r + delta >= m0, unit W_k, k = j - c(N)
        return sum((TRI[r]*self.ratio(k, r+self.c(N+1+m)-self.c(N)) for m in range(m0, 26) for r in range(m+1)),
                   Fr(1, 10**4) if k > K else Fr(0))
    def received(self, L):               # Lemma 5
        if self.c(4) != 12: return Fr(0)
        top = max(self.lam, Fr(4, 7)); best = Fr(0)
        for E in range(L-1, 3):
            best = max(best, sum(top**(self.c(5+r+d)-(E-r)-1-self.c(L+1))
                                 for r in range(E+1) for d in range(3-r) if E-r <= d))
        return best + (sum(top**(self.c(7)-i-2-self.c(2)) for i in range(3)) if L == 1 else 0)

def gains(q, L):
    """words p for which oSo.p ends in a power while So.p is good (Lemma 4)"""
    S = '0'*L; N = L+1
    if L == 3 and q.c(4) == 12: return [('1'+S+'1')*3] if q.c(5) == 15 else [(x+'1'+S+'1')*3 for x in '01']
    p = ((S+'1')*9)[:q.c(N)-1]
    out = [p+x for x in '01' if q.good(S+'1'+p+x)]
    p2 = (('1'+S+'1')*9)[:q.c(N+1)]
    if L < 3 and q.good(S+'1'+p2): out.append(p2)
    return out

def main():
    print('class from   c(2..5)        L  y   fee < gap          k      (k = 14 stands for all k > 13)')
    ok = True; lines = 0
    for eps in (Fr(0), Fr(1,4), Fr(1,3), Fr(1,2), Fr(2,3), Fr(3,4), Fr(4,5)):
        q = Class(eps); ok &= q.shorter()
        print(f'{str(eps):10} {[q.c(p) for p in range(2,6)]}  lam {float(q.lam):.4f} rho {float(q.rho):.4f} b {float(q.bl):.4f}..{float(q.bh):.4f}')
        for L in (1, 2, 3):
            N = L+1; S = '0'*L; long_ = L == 3 and q.c(4) == 12; best = None
            rec = q.received(L) if L < 3 else Fr(0)
            for k in range(K+2):
                gap = Fr(0)
                for p in gains(q, L):
                    d = len(p)-q.c(N)
                    if k <= K and k < d: continue
                    left = [k-d] if k <= K else range(K+1-d, K+2)
                    gap += min(q.lower(S+'1'+p, i) for i in left)*q.low(k, d)
                fee = q.fee(N, k, 3 if long_ else 0)+rec
                if (fee > 0 or gap < 0) and (best is None or gap-fee < best[0]): best = (gap-fee, fee, gap, k)
            lines += 1; ok &= best[0] > 0
            print(f'{"":27}{L}  o   {float(best[1]):.4f} < {float(best[2]):.4f}   {best[3]}')
        for L in (1, 2):
            S = '0'*L; N = L+1; t0 = q.c(N)-3; best = None
            top = max(q.fee(N, i, 0) for i in range(K+2))+q.received(L)
            for k in range(K+2):
                gap = q.lower(S+'1110', k) - Fr(1, 10**6)
                gap -= sum(TRI[m]*q.ratio(k, m+q.c(a+m)-3) for a in range(2, L+2) for m in range(20))
                fee = top*q.ratio(k, t0)
                if best is None or gap-fee < best[0]: best = (gap-fee, fee, gap, k)
            lines += 1; ok &= best[0] > 0
            print(f'{"":27}{L}  a   {float(best[1]):.4f} < {float(best[2]):.4f}   {best[3]}')
    print(lines, 'lines,', 'all hold' if ok else 'SOME FAIL')
if __name__ == '__main__': main()

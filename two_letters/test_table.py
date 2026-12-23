"""Exact counts for 1 <= k <= J against the bounds of table.py, also at exponents inside a class. Needs ./exactF."""
import subprocess, sys
from fractions import Fraction as Fr
from table import Class, gains, K
J = int(sys.argv[1]); n = bad = 0; tight = {}
starts = (Fr(0), Fr(1,4), Fr(1,3), Fr(1,2), Fr(2,3), Fr(3,4), Fr(4,5), Fr(1))
for lo, hi in zip(starts, starts[1:]):
    q = Class(lo); words = ['00', '01', '0001', '0110', '01110']+(['0101011'] if q.c(2) == 5 else [])
    for L in (1, 2, 3): words += ['0'*L+'1'+p for p in gains(q, L)]
    words = [h for h in dict.fromkeys(words+['01110','001110']) if q.good(h)]
    for eps in sorted({Fr(a, b) for b in range(1, 10) for a in range(b) if lo <= Fr(a, b) < hi}):
        out = subprocess.run(['./exactF', str(eps.numerator), str(eps.denominator), str(J)], input='\n'.join(['0']+words), capture_output=True, text=True).stdout
        T = {l.split()[0]: list(map(int, l.split()[1:])) for l in out.splitlines()}; W = T['0']
        assert W[:K+1] == q.W, 'W_k is not constant on the class'
        for k in range(K+1, J+1):
            n += 2; bad += not q.rho <= Fr(W[k-1], W[k]) <= q.lam; bad += not q.bl <= Fr(T['01'][k-1], W[k]) <= q.bh
        for h in words:
            for k in range(1, J+1):
                x = Fr(T[h][k], W[k]); y = q.lower(h, min(k, K+1)); n += 1
                if y > x: bad += 1; print('VIOLATION', eps, h, k, float(x), float(y))
                elif k > K: tight[h] = min(tight.get(h, 9), float(x-y))
    print('class from', lo, 'comparisons', n, 'violations', bad, flush=True)
print('least slack', min(tight.values()))

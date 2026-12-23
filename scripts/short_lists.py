"""Exact checks for the section on lists of two letters: q = 2 with beta >= 4.

Part 1: growth and the table of comparisons, with fractions.
Part 2: for many exponents and all S: the gap word is good, the word that it replaces is not,
and the visible periods cost at most the stated bound."""
from fractions import Fraction as F
import math

def show(name, fee, gap):
    assert fee < gap, name
    print(f"  {name}: {math.ceil(fee*10**4)/10**4:.4f} < {math.floor(gap*10**4)/10**4:.4f}")

# ---------- 1. constants ----------
V = {}
for name, lam, kap in (("q=2, beta=4", F(25, 43), 3), ("q=2, beta>4", F(8, 15), 4)):
    growth = 1/lam + lam**kap + lam**(kap+2)/(1-lam**3)
    assert growth <= 2 and 1/lam <= 2 - F(1, 2**(kap-1))
    g = 1/((1-lam**3)*(1-2*lam**4)); A = lam**(kap+3)*g; phi = lam**3*g
    t = lam**10/(1-lam**3)
    V3 = lam + (lam**11+lam**15)/(1-lam**15)
    print(f"{name}: growth {float(growth):.5f} <= 2, A = {float(A):.4f}")
    if kap == 3:
        psi = lam**7 + lam**8
        V[name] = {1: lam**2 + lam**8/(1-lam**3), 2: F(1, 2) + lam**5 + t, 'long': V3}
        show("aligned, L=1", phi+psi, 1-A-V[name][1]); show("aligned, L=2", phi+psi, 1-A-V[name][2])
    else:
        psi = 10*lam**12
        V[name] = {'al': F(1, 2) + lam**6/(1-lam**5) + t, 'non': lam**3 + lam**9/(1-lam**6), 'long': V3}
        show("not aligned", phi+psi, 1-A-V[name]['non']); show("aligned", phi+psi, 1-A-V[name]['al'])
        show("long (b)", sum(2**r*lam**(r+3*n+1) for n in range(2, 60) for r in range(n+2)) + F(1, 10**9), 1-A-V3)
    show("long (a)", g-1-lam**3-2*lam**4, 1-A-V3)
    show("letter of S", lam**3*(phi+psi), 1-A-lam**3/(1-lam)-phi)

# ---------- 2. gap words ----------
def seq(al, plus): return (lambda p: math.floor(al*p)+1) if plus else (lambda p: math.ceil(al*p))
def matches(h, P):
    d = 0
    while d+P < len(h) and h[-1-d] == h[-1-d-P]: d += 1
    return d
def good(w, c): return all(matches(w[:n], P) < c(P) for n in range(2, len(w)+1) for P in range(1, n))
def cost(h, c, lam, q):
    v = F(0)
    for P in range(1, len(h)):
        d = matches(h, P)
        if d: v += F(1, q) if P == 1 and c(1)-d == 1 else lam**(c(P)-d)
    return v
def per(S, n): return ((S+'o')*(n//(len(S)+1)+1))[:n]
def test(S, tail, repl, c, lam, q, bound):
    assert not good('o'+S+'o'+tail, c) and good(S+'o'+repl, c)
    assert cost(S+'o'+repl, c, lam, q) <= bound, (S, repl)
n2 = 0
for m in (3, 4, 5, 6):
    for al, pl in [(F(m), 0), (F(m), 1)] + [(m+F(j, 24), b) for j in range(1, 24) for b in (0, 1)] + [(m+1-F(1, 60), 0)]:
        c = seq(al, pl); k = c(1); b4 = al == 3 and not pl
        lam = F(25, 43) if b4 else F(8, 15); v = V["q=2, beta=4" if b4 else "q=2, beta>4"]
        for L in range(1, k+1):
            S = 'a'*L; M = c(L+1); n2 += 1
            if M % (L+1): test(S, per(S, M), per(S, M-1)+'o', c, lam, 2, v['non'])
            elif L < k: test(S, per(S, M), per(S, M-1)+'a', c, lam, 2, v[L] if b4 else v['al'])
            else:
                p = ('o'+S+'o')*k if c(L+2) == k*(L+2) else ('ao'+S+'o')*k
                test(S, p, p, c, lam, 2, v['long'])
print(f"gap words confirmed: {n2}")

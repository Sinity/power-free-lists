"""Exact small-case test of the lower bound (Lemma 2), the gap for a letter of S (Lemma 4) and the start of the equality proof.
Usage: numeric.py I, with I from 0 to 5 for the cases in the last line."""
from fractions import Fraction as Q
from functools import lru_cache
import itertools
from runs import cfun,endrun,endbad,good
def F(h,k,q,c):
    if k==0:return 1
    return sum(F(h+(x,),k-1,q,c) for x in range(q) if not endbad(h+(x,),c))
def run(q,be,plus,K,LS):
    c=cfun(be,plus);lam=Q(5,18) if q==4 else Q(2,5);ka,mu=(2,1) if q==4 else (2,2)
    g=1/((1-lam**mu)*(1-q*lam**(mu+1)));A=lam**(ka+mu)*g
    W=[F((0,),k,q,c) for k in range(K+1)];assert all(W[k+1]*lam>=W[k] for k in range(K))
    n4=gx=0;worst=None
    for L in range(1,LS+1):
        for S in itertools.product(range(q),repeat=L):
            if any(S[i]>max(S[:i],default=-1)+1 for i in range(L)) or not good(S,c):continue
            f=[F(S,k,q,c) for k in range(K+1)]
            s=sum(lam**(c(P)-d) for P in range(1,L) for d in [endrun(S,P)] if d)
            assert all(f[k]>=(1-A-s)*W[k] for k in range(K+1));n4+=1
            o=max(S)+1
            if o<q:
                fo=[F(S+(o,),k,q,c) for k in range(K+1)]
                for y in set(S):
                    r=S[::-1].index(y);fy=[F(S+(y,),k,q,c) if not endbad(S+(y,),c) else 0 for k in range(K+1)]
                    for k in range(K+1):
                        lo=(1-A-lam**3/(1-lam)-lam**mu*g)*W[k-c(r+1)] if k>=c(r+1) else 0
                        assert fo[k]-fy[k]>=lo,(S,y,k);gx+=1
                        if k>=c(r+1):
                            v=Q(fo[k]-fy[k],W[k-c(r+1)]);worst=v if worst is None else min(worst,v)
    for i in range(1,c(1)):
        for k in range(K+1): assert (F((0,)*i+(1,),k,q,c)>F((0,)*(i+1),k,q,c))==(k>=c(1)-i)
    print(f'q={q} beta={be}{"+" if plus else ""} K={K} |S|<={LS}: Lemma 2 on {n4} words, Lemma 4 on {gx} triples, smallest gap ratio {float(worst):.3f}')
import sys
i=int(sys.argv[1])
run(*[(3,Q(3),0,9,5),(3,Q(3),1,9,5),(3,Q(7,2),0,9,4),(4,Q(2),1,7,4),(4,Q(5,2),0,7,4),(4,Q(3),0,7,4)][i])

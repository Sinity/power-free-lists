# all moved words (S=aaa, c(4)=12, r+delta<=2): receiver = first fresh edge after X whose S'' is no run of 3 letters
from itertools import product
from collections import defaultdict
def seq(num,den): return lambda p:2*p+num*p//den+1
def good(w,c):
    n=len(w)
    return not any(all(w[i]==w[i-p] for i in range(s+p,s+p+c(p))) for p in range(1,n) for s in range(0,n-p-c(p)+1))
def S(w,m):                                     # longest suffix with at most m letters
    i=len(w)
    while i>0 and len(set(w[i-1:]))<=m: i-=1
    return w[i:]
tot=0; worst=0
for num,den in ((3,4),(4,5),(5,6),(6,7),(15,16)):
    c=seq(num,den); rec=defaultdict(list); kinds=defaultdict(int)
    for m in range(3):
        for r in range(m+1):
            dl=m-r
            for Dp in product('aoze',repeat=dl):
                for Y in product('az',repeat=r):
                    X=''.join(Dp)+'oaaaz'+''.join(Y); P=len(X); w=(X*9)[:P+c(P)]
                    if not good(w[:-1],c): continue
                    if not good(S(w,2),c): continue       # the power would lie in S_2(w)
                    # last fresh letter of X must be this z (Y in {a,z}: yes)
                    for t in range(P,len(w)):
                        v=w[:t]
                        if w[t] in set(S(v,2)) or len(set(S(v,2)))<2: continue
                        L2=len(S(v,1))
                        if L2==3: continue
                        break
                    else: raise SystemExit('no receiver '+w)
                    n=t-P; exp=c(P)-n-1-c(L2+1); E=len(Y)+n
                    third = n>dl
                    assert exp>=0
                    # the edge knows everything before it: v and the letter; two words meet if one history ends the other
                    rec[(v+w[t])].append((r,dl,n)); kinds[(L2,third,r,dl,n,exp)]+=1; tot+=1
    # total received at an edge: words whose histories are compatible (one a suffix of the other)
    keys=list(rec); best=defaultdict(float)
    for k in keys:
        tw=[x for k2 in keys if k.endswith(k2) for x in rec[k2]]
        L2=len(S(k[:-1],1)); s=sum(.57**(c(5+r+d)-n-1-c(L2+1)) for r,d,n in set(tw))
        best[L2]=max(best[L2],s)
        assert len(set(tw))==len(tw)
    print(num,den,'kinds (L2, third payer, r, delta, letters before, exponent):',sorted(kinds),'\n   received at most',dict(best))
print('moved words checked',tot)

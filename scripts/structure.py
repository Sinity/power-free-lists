"""Checks the combinatorial part of the gap lemmas on explicit words: the history h is good, the word after oSo
(or Sy) is bad, and sum lam^(c(P)-d(P)) over the visible periods of h is at most the claimed V. Also decodes both payers."""
from fractions import Fraction as Q
import random,sys,math,time
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); T0=time.time(); LIMIT=float(sys.argv[2]) if len(sys.argv)>2 else 60
from runs import cfun,endrun,endbad,good
def vis(h,c,lam):
    s=Q(0)
    for P in range(1,len(h)):
        d=endrun(h,P)
        if d: s+=lam**(c(P)-d)
    return s
def per(w,n): return tuple(w[i%len(w)] for i in range(n))
def randS(q,c,lo,hi):
    """good word with exactly q-1 letters 1..q-1; mixes random and repetitive extension"""
    n=rnd.randint(lo,hi);w=[];t=0
    while len(w)<n and t<400:
        t+=1
        if w and rnd.random()<.6: P=rnd.randint(1,len(w));x=w[-P]
        else: x=rnd.randint(1,q-1)
        if not endbad(tuple(w+[x]),c): w.append(x)
        elif rnd.random()<.1: del w[-rnd.randint(1,3):]
    return tuple(w)
def longS(q,c):
    "S = D b S' with S' short and D long"
    s1=randS(q-1,c,q-2,q)
    if len(set(s1))!=q-2:return None
    w=[q-1]+list(s1);t=0
    target=len(s1)+1+c(len(s1)+1)-1+rnd.randint(0,4)
    while len(w)<target and t<300:
        t+=1
        x=w[rnd.randint(0,len(w)-1)] if rnd.random()<.7 else rnd.randint(1,q-1)
        if rnd.random()<.05 and len(w)>len(s1)+3: w=w[2:];continue
        v=tuple([x]+w)
        if good(v[::-1],c): w=list(v)
    return tuple(w) if len(w)>=target else None
stats={}
def note(k): stats[k]=stats.get(k,0)+1
def one(q,be,plus):
    c=cfun(be,plus);lam=Q(5,18) if q==4 else Q(2,5) if q==3 else 1/(q-Q(2,5))
    T=lambda e:lam**e/(1-lam);V1=lam+lam**3/(1-lam**2)+T(q);V2=lam+T(4)
    S=longS(q,c) if rnd.random()<.6 else randS(q,c,q-1,14)
    if S is None or len(set(S))!=q-1 or not good(S,c):return
    L=len(S);o=0;assert good(S+(o,),c)
    # exchange lemma
    for y in set(S):
        r=S[::-1].index(y);R=S[L-r:];n=c(r+1)-1
        assert endbad((S+(y,)+per((y,)+R if r==0 else R+(y,),n)),c)
        h=S+(o,)+per(R+(o,),n)+(y,);assert good(h,c),(S,y,be)
        assert vis(h,c,lam)<=T(3);note('exchange')
    M=c(L+1);p=per(S+(o,),M-1);assert endbad((o,)+S+(o,)+p,c)
    last=None;seen=set()
    for i in range(L-1,-1,-1):
        seen.add(S[i])
        if len(seen)==q-1: j=i;break
    b=S[j];Sp=L-1-j;D=j            # S=D b S'
    long_=M%(L+1)==0 and D>=c(Sp+1)-1
    if M%(L+1): h=S+(o,)+p+(o,);assert good(h,c) and vis(h,c,lam)<=V2;note('unaligned')
    elif not long_: h=S+(o,)+p+(b,);assert good(h,c) and vis(h,c,lam)<=V1;note('aligned short')
    # shape T z E, |E|<=1, z not in T
    if M%(L+1)==0:
        for e in (0,1):
            if L<=e+1 or S[L-1-e] in S[:L-1-e]:continue
            z=S[L-1-e];E=S[L-e:]
            a=[x for x in set(S) if x!=z and x not in E] or [x for x in E if x!=z]
            if not a:continue
            h=S+(o,)+p+(a[0],);assert good(h,c) and vis(h,c,lam)<=V2,(S,be);note(f'T z E, |E|={e}, a {"outside" if a[0] not in E else "=E"}')
    if long_:
        assert L>=5;m=M//(L+1);d=m*(L+2)-c(L+2);assert d in(0,1)
        if d==0:
            p=per((o,)+S+(o,),c(L+2));h=S+(o,)+p
            assert endbad((o,)+S+(o,)+p,c) and good(h,c) and vis(h,c,lam)<=V2;note('long, oo')
        else:
            assert c(L+3)==m*(L+3)-1 and c(1)==m
            for x in set(S):
                p=per((x,o)+S+(o,),m*(L+3));h=S+(o,)+p
                assert endbad((o,)+S+(o,)+p,c) and good(h,c) and vis(h,c,lam)<=V2;note('long, x')
def suf(w,m):
    s=set();i=len(w)
    while i and len(s|{w[i-1]})<=m: i-=1;s.add(w[i])
    return w[i:]
def payers(q,be,plus):
    "random hidden power w; checks both payers and the margin of the second"
    c=cfun(be,plus);S=longS(q,c) if rnd.random()<.8 else randS(q,c,q-1,10)
    if S is None or len(set(S))!=q-1:return
    o=0;z=q;B=(rnd.choice([1,2,q+1]),)*rnd.randint(0,1)+(o,)+S;Y=tuple(rnd.choice(S+(z,)) for _ in range(rnd.randint(0,2)))
    X=B+(z,)+Y;P=len(X);pre=tuple(rnd.randint(0,q+1) for _ in range(rnd.randint(0,3)))
    w=pre+X+per(X,c(P))
    if not good(w[:-1],c) or not endbad(w,c) or not good(suf(w,q),c):return
    fresh=[i for i in range(1,len(w)) if len(set(suf(w[:i],q)))==q and w[i] not in suf(w[:i],q)]
    s0=len(pre);iz=max(i for i in fresh if s0<=i<s0+P);u=w[:iz];S=suf(u,q-1);L=len(S);r=s0+P-1-iz;de=iz-s0-L-1
    assert de>=0 and u[len(u)-L-1] not in S and len(w)-iz-1==r+c(P) and P==L+2+de+r;note('first payer')
    Sp=len(suf(u,q-2));D=L-1-Sp
    if r+de<=1 and c(L+1)%(L+1)==0 and D>=c(Sp+1)-1:
        i2=next(i for i in range(s0+P,len(w)) if w[i] not in S+(w[iz],));i=i2-s0-P;assert i<=de and i2 in fresh
        v=w[:i2];S2=suf(v,q-1);E=S2[len(S2)-r-i:];assert S2[len(S2)-r-i-1]==w[iz] and w[iz] not in S2[:len(S2)-r-i-1]
        mu=math.floor(be-1);m=c(L+1)//(L+1);x=mu*m*(q-1);mar=len(w)-i2-1-c(len(S2)+1)
        assert mar>=x+mu*(de-i)-i-1;note('second payer')
R1=[Q(2),Q(9,4),Q(7,3),Q(5,2),Q(8,3),Q(14,5),Q(29,10),Q(44,15),Q(3),Q(7,2),Q(39,10),Q(4),Q(5)]
while time.time()-T0<LIMIT:
    q=rnd.choice([3,4,4,5]);be=rnd.choice(R1);plus=rnd.random()<.4
    if be==2 and not plus or q==3 and be<3:continue
    if q==3 and rnd.random()<.3: be=rnd.choice([4-Q(1,8),4-Q(1,12),4-Q(1,20)])
    if q>3 and rnd.random()<.3: be=rnd.choice([3-Q(1,11),3-Q(1,16),3-Q(1,24),4-Q(1,20)])
    one(q,be,plus);payers(q,be,plus)
print(stats)

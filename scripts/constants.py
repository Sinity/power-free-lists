"""Every numerical inequality of the proof, in exact rational arithmetic.
Regime 1: q >= 4, beta > 2, evaluated at q=4.  Regime 2: q = 3, beta >= 3.
All fees increase, and all gaps decrease, when lam or q*lam grow or kappa, mu, m shrink; so these are the worst cases."""
from fractions import Fraction as Q
import math
def check(name,ok,*v): print('ok ' if ok else 'BAD',name,*(f'{float(x):.4f}' for x in v)); assert ok
def ranges():
    "condition (*) for exponents: N | c(N) for some N >= c(q-1)+q-1 only if m-1/((m+1)(q-1)) <= alpha <= m"
    for q in (3,4,5,6):
        least=None
        for plus in (0,1):
            for den in range(1,60):
                for num in range(2*den,5*den+1):
                    be=Q(num,den);al=be-1
                    if be==2 and not plus or q==3 and be<3: continue
                    c=(lambda p:math.floor(al*p)+1) if plus else (lambda p:math.ceil(al*p))
                    if any(c(N)%N==0 for N in range(c(q-1)+q-1,400)):
                        assert any(m-Q(1,(m+1)*(q-1))<=al<=m for m in range(2,6)),(q,be)
                        if be!=3: least=be if least is None else min(least,be)
        print('q =',q,'least exponent other than 3 where (*) fails:',least)
def regime(q,ka,mu,lam,m):
    print(f'--- q={q}: kappa>={ka}, mu>={mu}, lambda={lam}, m>={m}')
    b=1/lam
    # growth: b <= q - sum_p b^(1-c(p)), c(p) >= kappa+mu(p-1)
    check('growth',b**(1-ka)/(1-lam**mu)<=q-b,b**(1-ka)/(1-lam**mu),q-b)
    rho=q*lam**(mu+1);g=1/((1-lam**mu)*(1-rho));A=lam**(ka+mu)*g
    T=lambda e:lam**e/(1-lam)
    V1=lam+lam**3/(1-lam**2)+T(q);V2=lam+T(4);x=mu*2*(q-1)  # xi=mu*m*(q-1), m>=2; m>=3 for q=3 only in row 5
    check('T(2)<=lam, V2<=V1',T(2)<=lam and V2<=V1,T(2),lam,V2,V1)
    phi=lam**mu*g;rec=lam**(x-1)+lam**(x-2)
    print('    rho,g,A,x,rec =',rho,g,float(A),x,float(rec))
    check('row 1 direct gap',phi<1-A-V1,phi,1-A-V1)
    check('row 2 letters of S, one payer',lam**mu*phi<1-A-T(3)-phi,lam**mu*phi,1-A-T(3)-phi)
    check('row 3 second payer',phi+rec<1-A-V2,phi+rec,1-A-V2)
    check('row 4 long, c(L+2)=m(L+2)',g-1-lam**mu-rho<1-A-V2,g-1-lam**mu-rho,1-A-V2)
    # row 5: r+delta=n+1, exponent r-1+e(n), e(n)=mn for n<=4, then 4m+mu(n-4)
    s=Q(0);N=60
    for n in range(1,N+1):
        e=m*n if n<=4 else 4*m+mu*(n-4)
        s+=lam**(e-1)*sum((q*lam)**r for r in range(n+2))
    # tail n>N: at most (n+2)(q lam)^(n+1) lam^(mu n-1) <= (n+2)*q*rho^n; ratio of successive terms <= rho(N+4)/(N+3)
    ratio=rho*Q(N+4,N+3);s+=(N+3)*q*rho**(N+1)/(1-ratio)
    check('row 5 long, c(L+2)=m(L+2)-1',s<(q-1)*(1-A-V2),s,(q-1)*(1-A-V2))
    check('row 6 letters of S',lam**mu*(phi+rec)<1-A-T(3)-phi,lam**mu*(phi+rec),1-A-T(3)-phi)
    check('y^kappa has continuations',A+lam+lam**3/(1-lam**2)<1,A+lam+lam**3/(1-lam**2))
regime(4,2,1,Q(5,18),2); regime(3,2,2,Q(2,5),3)
ranges()

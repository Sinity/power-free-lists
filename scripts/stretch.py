import sys
from fractions import Fraction as Fr
from math import ceil,floor
def good(w,c):
    n=len(w)
    for p in range(1,n):
        d=0
        for i in range(p,n):
            d=d+1 if w[i]==w[i-p] else 0
            if d>=c(p): return False
    return True
tm=[bin(i).count('1')%2 for i in range(400)]
m=bad=0
# (exponent, 1 for a plus); "python3 stretch.py below4" takes exponents between 3 and 4
if 'below4' in sys.argv[1:]:
    STRETCH=[(3,1),(Fr(28,9),0),(Fr(13,4),1),(Fr(10,3),0),(Fr(7,2),0),(Fr(7,2),1),(Fr(11,3),1),(Fr(15,4),1),(Fr(19,5),1),(Fr(35,9),1)]
    STRICT=[(3,1),(Fr(13,4),1),(Fr(7,2),0),(Fr(7,2),1),(Fr(11,3),1),(Fr(15,4),1),(Fr(19,5),1)]
else:
    STRETCH=[(4,0),(4,1),(Fr(17,4),0),(Fr(9,2),0),(Fr(9,2),1),(5,0),(5,1),(Fr(11,2),1),(6,0),(7,1)]
    STRICT=[(4,0),(4,1),(Fr(9,2),0),(5,0),(5,1),(6,0)]
for b,pl in STRETCH:
    a=Fr(b)-1; c=(lambda p:floor(a*p)+1) if pl else (lambda p:ceil(a*p)); K=c(1)
    for i in range(1,330):
        if tm[i]==tm[i+1] and i<330:
            l=max(0,i-60); w=tm[l:i]+[tm[i]]*K+tm[i+2:i+62]; m+=1
            if not good(w,c): bad+=1
print('stretched words',m,'not good',bad)
def F(h,k,c,q):
    def ok(w):
        n=len(w)
        for p in range(1,n):
            d=0
            while d+p<n and w[n-1-d]==w[n-1-d-p]:
                d+=1
                if d>=c(p): return False
        return True
    if k==0: return 1
    return sum(F(h+(a,),k-1,c,q) for a in range(q) if ok(h+(a,)))
m=bad=0
for b,pl in STRICT:
    a=Fr(b)-1; c=(lambda p:floor(a*p)+1) if pl else (lambda p:ceil(a*p)); K=c(1)
    for i in range(1,K):
        for k in range(K-i,12):
            m+=1; bad+= not F((0,)*i+(1,),k,c,2)>F((0,)*(i+1),k,c,2)
print('q=2 strict comparisons',m,'failures',bad)

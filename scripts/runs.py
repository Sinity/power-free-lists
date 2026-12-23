import math
def cfun(be,plus):
    a=be-1
    return (lambda p:math.floor(a*p)+1) if plus else (lambda p:math.ceil(a*p))
def endrun(h,P):
    d=0;n=len(h)
    while d+P<n and h[n-1-d]==h[n-1-d-P]:d+=1
    return d
def endbad(h,c): return any(endrun(h,P)>=c(P) for P in range(1,len(h)))
def good(h,c): return not any(endbad(h[:i],c) for i in range(1,len(h)+1))

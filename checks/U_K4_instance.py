from bisect import bisect_right
from fractions import Fraction

n,m=4,4
clauses=[(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
A=(0,4,8,16,17);B=(1,2,10,14,18);U=tuple(sorted(A+B))
def p(x):return 1166*x+x*x
J=1; beta=40*n+12; G0=p(18)+1
L=beta*(n*G0+1)
tau=5*n*(2*m+1)
def psi(u,w,x):
    shift=(u%2==1 and u<=2*m-1 and w in clauses[(u-1)//2] and x in B)
    return u*L+beta*(1+(w-1)*G0+p(x)) + int(shift)

P = set(u*L for u in range(2*m+3))
for u in (0,2*m+1):
    for w in range(1,n):P.add(u*L+beta*w*G0+beta//2)
for k,cl in enumerate(clauses,1):
    a,b,c=cl
    for u in (2*k-1,2*k):
        if a>1:P.add(u*L+beta*(a-1)*G0+beta//2)
        if c<n:P.add(u*L+beta*c*G0+beta//2)
P=sorted(P); t=[0]
for j in range(1,len(P)):
    t.append(t[-1]+j*(P[j]-P[j-1]))

def F(z):
    j=bisect_right(P,z)-1
    if j==len(P)-1: return t[-1]
    if j<0:raise ValueError(z)
    return t[j]+(j+1)*(z-P[j])

ivs=[]
for u in range(2*m+1):
 for w in range(1,n+1):
  for x in U:
   s=psi(u,w,x); e=s+L
   ivs.append((F(s),F(e),u,w,x))
assert len(ivs)==360
starts=[iv[0] for iv in ivs]
ends=[iv[1] for iv in ivs]
K0=[i for i,iv in enumerate(ivs) if iv[-1] in A]
assert len(K0)==tau

def lam_at(x, ids=None):
    if ids is None: ids=range(len(ivs))
    return sum(min(max(x-ivs[i][0],0),ivs[i][1]-ivs[i][0]) for i in ids)

def H(times,x):return sum(max(x-p,0) for p in times)

def zone_type(j):
    p0,p1=P[j:j+2];u=p0//L
    if u==0:
        return ('create',next(w for w in range(1,n+1) if any(p0<psi(0,w,x)<p1 for x in U)))
    if u==2*m+1:
        return ('terminate',next(w for w in range(1,n+1) if any(p0<psi(2*m,w,x)+L<p1 for x in U)))
    k=(u+1)//2
    a,b,c=clauses[k-1]
    # if actual three clause wires events in zone
    if p0 < (u*L+beta*(1+(a-1)*G0+p(0))) <p1:
        return ('positive' if u%2==1 else 'reverse',k)
    return ('neutral',k)

def Ezone(j,x):
    typ,w=zone_type(j); k= w
    if typ=='neutral':return 0
    if typ=='create':
        return max(H([F(psi(0,w,y)) for y in A],x), H([F(psi(0,w,y)) for y in B],x))
    if typ=='terminate':
        return -min(H([F(psi(2*m,w,y)+L) for y in A],x), H([F(psi(2*m,w,y)+L) for y in B],x))
    if typ=='positive':
        c=clauses[k-1][-1]
        e0=[F(psi(2*k-2,c,y)+L) for y in B]
        dz=(j+1)*J
        return -sum(min(dz,max(x-zz,0)) for zz in e0)
    if typ=='reverse':
        a=clauses[k-1][0]
        s0=[F(psi(2*k,a,y)) for y in B]
        dz=(j+1)*J
        return sum(min(dz,max(x-zz,0)) for zz in s0)

Cbound=[0]
zt=[]
for j in range(len(P)-1):
    typ,w=zone_type(j); zt.append((typ,w))
    a0=sum(ivs[i][0]<t[j]<ivs[i][1] for i in K0)
    cnext=Cbound[-1] + a0*(t[j+1]-t[j]) + Ezone(j,t[j+1])
    assert Ezone(j,t[j])==0,(j,typ,Ezone(j,t[j]))
    Cbound.append(cnext)

def C(x):
    j=bisect_right(t,x)-1
    if j>=len(P)-1: return Cbound[-1]
    a0=sum(ivs[i][0]<t[j]<ivs[i][1] for i in K0)
    return Cbound[j]+a0*(x-t[j])+Ezone(j,x)

# dual normalized Y weights
r=len(P)-1
y=[(Fraction(1,j)-Fraction(1,j+1))/L for j in range(1,r)] + [Fraction(1,r*L)]
dual=sum(yk*Cbound[j+1] for j,yk in enumerate(y))
print('n,m,L,tau,P',n,m,L,tau,len(P),'time_max',t[-1], 'Cmax',Cbound[-1]);print('zones',zt)
print('dual',dual,'expected',tau)
print('K0 surplus at checkpoints',[(j,Cbound[j]-lam_at(t[j],K0)) for j in range(len(t)) if Cbound[j]!=lam_at(t[j],K0)])
print('candidate duals',set(sum(yk*min(max(t[j+1]-s,0),e-s) for j,yk in enumerate(y)) for s,e,*_ in ivs))

# test YES for minimal c=[(1,2,3)] with n=3 separately not yet
# construct all breakpoints and envelope crossings, with candidate endpoints, and handle safety
bps=set(t+starts+ends)
for j, (typ,w) in enumerate(zt):
    if typ in ('positive','reverse'):
        k=w; c=clauses[k-1][-1] if typ=='positive' else clauses[k-1][0]
        base=[F(psi(2*k-2,c,x)+L) if typ=='positive' else F(psi(2*k,c,x)) for x in B]
        delta=j+1
        bps.update(base); bps.update(e+delta for e in base)
    elif typ in ('create','terminate'):
        p0=[F(psi(0,w,x)) for x in A] if typ=='create' else [F(psi(2*m,w,x)+L) for x in A]
        p1=[F(psi(0,w,x)) for x in B] if typ=='create' else [F(psi(2*m,w,x)+L) for x in B]
        cuts=sorted(set(p0+p1+[t[j],t[j+1]]))
        for low,high in zip(cuts,cuts[1:]):
            dlow=H(p0,low)-H(p1,low); dhigh=H(p0,high)-H(p1,high)
            if dlow*dhigh<0:
                v=Fraction(low*dhigh-high*dlow,dhigh-dlow)
                assert v.denominator==1,('crossover noninteger',j,typ,v)
                bps.add(int(v))

bps=sorted(v for v in bps if t[0]<=v<=t[-1]); cs=[C(v) for v in bps]
print('bps',len(bps),'max_C_vs_L',Cbound[-1], lam_at(t[-1],K0))
print('K0 capacity diff min,max',min(C(v)-lam_at(v,K0) for v in bps),max(C(v)-lam_at(v,K0) for v in bps))


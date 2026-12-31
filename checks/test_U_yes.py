from fractions import Fraction
from bisect import bisect_right
from collections import Counter
U=[0,1,2,4,8,10,14,16,17,18];A=[0,4,8,16,17];B=[1,2,10,14,18]

def build_U(n,clauses):
 m=len(clauses);J=1;beta=40*n+12;G0=21313;L=beta*(n*G0+1)
 def val(w,x):return 1+(w-1)*G0+1166*x+x*x
 def sig(u,w,x):return u*L+beta*val(w,x)+(1 if u%2==1 and u<2*m and w in clauses[(u+1)//2-1] and x in B else 0)
 def midpoint(u,w):return u*L+beta*(w*G0)+beta//2 # between wire w and w+1
 Pc=set([u*L for u in range(0,2*m+3)])
 for u in [0,2*m+1]:
  for w in range(1,n):Pc.add(midpoint(u,w))
 for k,(a,b,c) in enumerate(clauses,1):
  for u in [2*k-1,2*k]:
   if a>1:Pc.add(midpoint(u,a-1))
   if c<n:Pc.add(midpoint(u,c))
 P=sorted(Pc)
 Fs=[0]
 for j in range(1,len(P)):Fs.append(Fs[-1]+j*(P[j]-P[j-1]))
 def F(q):
  i=bisect_right(P,q)-1
  if i<0 or i>=len(P):return None
  return Fs[i]+(i+1)*(q-P[i]) if i<len(P)-1 else Fs[i]
 windows={}
 for u in range(2*m+1):
  for w in range(1,n+1):
   for x in U:
    windows[(u,w,x)]=(F(sig(u,w,x)),F(sig(u,w,x)+L))
 K0=[windows[(u,w,x)] for u in range(2*m+1) for w in range(1,n+1) for x in A]
 def lam(win,t):s,e=win;return max(0,min(t,e)-s)
 def hinge(points,t):return sum(max(t-p,0) for p in points)
 def local_delta(zone,left,right,t):
  typ,k,w=zone
  if typ=='creation':
   return max(hinge([windows[(0,w,x)][0] for x in A],t),hinge([windows[(0,w,x)][0] for x in B],t))
  if typ=='termination':
   return -min(hinge([windows[(2*m,w,x)][1] for x in A],t),hinge([windows[(2*m,w,x)][1] for x in B],t))
  if typ=='positive':
   wire=clauses[k-1][2]
   delta=bisect_right(Fs,right)-bisect_right(Fs,left) # not used
   idx=bisect_right(Fs,left)-1
   d=(idx+1)*J
   return -sum(min(d,max(t-windows[(2*k-2,wire,x)][1],0)) for x in B)
  if typ=='reverse':
   wire=clauses[k-1][0]
   idx=bisect_right(Fs,left)-1
   d=(idx+1)*J
   return sum(min(d,max(t-windows[(2*k,wire,x)][0],0)) for x in B)
  return 0
 zones=[]
 for j in range(1,len(P)):
  left=Fs[j-1];right=Fs[j]
  typ=('neutral',None,None)
  for w in range(1,n+1):
   if left<windows[(0,w,A[0])][0]<right:typ=('creation',None,w)
   if left<windows[(2*m,w,A[0])][1]<right:typ=('termination',None,w)
  for k,(a,b,c) in enumerate(clauses,1):
   if left<windows[(2*k-1,a,A[0])][0]<right:typ=('positive',k,None)
   if left<windows[(2*k,a,A[0])][0]<right:typ=('reverse',k,None)
  a0=sum(s<=left<e for s,e in K0)
  zones.append((left,right,typ,a0))
 Cs=[0]
 for l,r,typ,a0 in zones:
  Cs.append(Cs[-1]+a0*(r-l)+local_delta(typ,l,r,r))
 def cap(t):
  i=bisect_right(Fs,t)-1
  if i==len(zones):return Cs[-1]
  if i<0:return 0
  l,r,typ,a0=zones[i]
  return Cs[i]+a0*(t-l)+local_delta(typ,l,r,t)
 return windows,zones,cap,Fs,Cs,K0,P

def audit(n,clauses,assignment):
 wins,zones,C,ts,values,K0,P=build_U(n,clauses);m=len(clauses)
 target=5*n*(2*m+1)
 K=[wins[(u,w,x)] for u in range(2*m+1) for w in range(1,n+1) for x in (B if assignment[w-1] else A)]
 def cons(t):return sum(max(0,min(t,e)-s) for s,e in K)
 checkpoints=[(j,t,C(t)-cons(t)) for j,t in enumerate(ts)]
 allpoints=set(ts)
 for s,e in K:allpoints.update((s,e))
 for s,e in wins.values():allpoints.update((s,e))
 # creation termination envelope can cross in intervals between candidate endpoints, test midpoints
 allpoints=sorted(allpoints)
 # For the one-clause tests include all possible crossings of the two
 # piecewise-affine envelopes. Midpoints are also checked in both suites.
 extra=set()
 if m==1:
  for left,right,typ,_ in zones:
   tag,k,w=typ
   if tag not in ('creation','termination'):continue
   u,side=(0,0) if tag=='creation' else (2*m,1)
   def gap(t):
    return sum(max(0,t-wins[u,w,x][side])*(1 if x in A else -1) for x in U)
   cuts=[t for t in allpoints if left<=t<=right]
   for a,b in zip(cuts,cuts[1:]):
    da,db=gap(a),gap(b)
    if da*db<0:extra.add(a+Fraction(da*(b-a),da-db))
 allpoints+= [Fraction(a+b,2) for a,b in zip(allpoints,allpoints[1:])]+list(extra)
 diff=min((C(t)-cons(t),t) for t in allpoints)
 L=(40*n+12)*(n*21313+1)
 weights=[Fraction(1,j*L)-Fraction(1,(j+1)*L) for j in range(1,len(ts)-1)]+[Fraction(1,(len(ts)-1)*L)]
 # weights length r = len(ts)-1
 assert len(weights)==len(ts)-1
 dual=sum(y*C(t) for y,t in zip(weights,ts[1:]))
 return {'n':n,'m':m,'variables':len(wins),'zones':len(zones),'target':target,'dual':dual,'max_checkpoint_gap':max(abs(v) for _,_,v in checkpoints),'min_gap':diff,'C_end':values[-1]}
if __name__=='__main__':
 print(audit(3,[(1,2,3)],[1,0,0]))
 print(audit(3,[(1,2,3)],[0,1,0]))
 print(audit(3,[(1,2,3)],[0,0,1]))
 print(audit(4,[(1,2,3),(1,2,4),(1,3,4)],[1,0,0,0]))

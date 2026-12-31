# Integer checks of the time realization in Appendix D (Lemmas D.6 to D.8 and Theorem D.10).
from itertools import product,accumulate
from collections import Counter,defaultdict
from bisect import bisect_right
from math import lcm
import random,json
rng=random.Random(20261125)
def build(k,n,S):
 H=3**((n-1).bit_length()); M=8*H; R=2*H; A=M*H+H; V=2*M*H
 gam=[sum(((a>>t)&1)*3**t for t in range((n-1).bit_length())) for a in range(n)]
 E={};c={};top=12*k+10;skip=set()
 L=lambda o,v:(o+v,v); B=lambda o,v:(o+v+1,v)
 def add(a,b,t,i,j=None):
  assert (b[0]-a[0],b[1]-a[1]) in [(1,0),(0,1)] and (a,b) not in E
  E[a,b]=(t,i,j);c.setdefault(a,0);c.setdefault(b,0)
 def path(P,t,i,j=None,omit=()):
  for a,b in zip(P,P[1:]):
   if (a,b) not in omit:add(a,b,t,i,j)
 def band(o,D,t,i):
  for v in range(1,top):
   p=(o+v,v+1) if v in D else B(o,v)
   t1,j1=('RC',v//12-1) if t=='ROW' and v%12==0 and v//12<=k else (t,None)
   t2,j2=('RS',(v+1)//12-1) if t=='ROW' and (v+1)%12==0 and (v+1)//12<=k else (t,None)
   add(L(o,v),p,t1,i,j1);add(p,L(o,v+1),t2,i,j2)
 DR={12*j+6 for j in range(1,k+1)};DP=DR|{12*j for j in range(1,k+1)}
 for i in range(k):
  o=16*(i+1);src=(o+1,0);sink=L(o+8,top)
  add(src,L(o,1),'ROW',i);band(o,DR,'ROW',i);path([(u,top) for u in range(o+top,o+top+9)],'ROW',i)
  path([(u,0) for u in range(o+1,o+10)],'RP',i);add(B(o+8,0),L(o+8,1),'RP',i);band(o+8,DP,'RP',i);c[src]=R;c[sink]=-R
  for j in range(k):
   v=12*(j+1);u=o+v;skip.add(((u,v),(u+1,v)));s=(u,v-3)
   path([s,(u,v-2),(u,v-1)],'SELP',i,j);path([s,(u+1,v-3),(u+1,v-2),(u+1,v-1),(u+1,v)],'SELM',i,j);c[s]=A;c[u,v]=-A
 for j in range(k):
  v=12*(j+1);l=v+6;r=v+16*k+17;s=(l,v);t=(r,v+6)
  path([(u,v) for u in range(l,r+1)],'COL',j,omit=skip);path([(r,y) for y in range(v,v+7)],'COL',j)
  path([(l,y) for y in range(v,v+7)],'CP',j);path([(u,v+6) for u in range(l,r+1)],'CP',j);c[s]=M*R;c[t]=-M*R
 def val(t,a,b=0,a2=0):
  x,y=gam[a],gam[b]
  return {'ROW':2*x,'RP':R-2*x,'COL':2*M*x,'CP':M*(R-2*x),'SELP':A-x-M*y,'SELM':x+M*y,'RC':x+M*y,'RS':2*gam[a2]+A-x-M*y}[t]
 D={}
 for e,(t,i,j) in E.items():
  if j is None:D[e]={val(t,a) for a in range(n)}
  elif t=='RC':D[e]={val(t,a,b) for a,b in product(range(n),repeat=2)}
  elif t=='RS':D[e]={val(t,a,b,a2) for a,b in S[i,j] for a2 in range(n)}
  else:D[e]={val(t,a,b) for a,b in S[i,j]}
 sol=next((v for v in product(range(n),repeat=2*k) if all((v[i],v[k+j]) in S[i,j] for i in range(k) for j in range(k))),None)
 X=None if sol is None else {e:val(t,sol[i+(k if t in ('COL','CP') else 0)]) if j is None else val(t,sol[i],sol[k+j],sol[i]) for e,(t,i,j) in E.items()}
 return E,c,D,V,X

def check(k,n,S):
 E,c,D,V,X=build(k,n,S);cnt=Counter();bad=Counter()
 def ck(key,b):cnt[key]+=1;bad[key]+=not b
 nl=40*k+12;G=50*nl*V;g=G*(16*k+23);hs=16*k+23
 P=[0];theta=[0];owner={};node={}
 def per(h,a=None):
  q=len(P);P.append(P[-1]+h*G);theta.append(theta[-1]+h*G*q)
  if a is not None:owner[a]=q;node[q]=a
 for ell in range(17,40*k+29):
  ds=list(range(ell%2,16*k+18,2));per(ds[0]+2)
  for d in ds:per(2,((ell+d)//2,(ell-d)//2))
  per(hs-ds[-1]-4)
 Q=len(P)-1;assert P[-1]==nl*g
 def phys(p):
  q=bisect_right(P,p);return theta[q-1]+(p-P[q-1])*q,q
 def win(e,x):
  a,b=e;ell=sum(a);i=a[0]-a[1]+(2 if b[1]>a[1] else 3);z=10*nl*V+10*V*(ell-17);p=(ell-17)*g+i*G+z+V-x
  s,qs=phys(p);t,qt=phys(p+g);return s,t,qs,qt,p,i
 def coverage(W):
  C=[0]*(Q+1)
  for s,t,qs,qt,*_ in W:
   for q in range(qs,qt+1):C[q]+=max(0,min(t,theta[q])-max(s,theta[q-1]))
  return C
 base=coverage(win(e,0) for e in E);Gamma=base.copy()
 for a,ca in c.items():Gamma[owner[a]]+=owner[a]*ca
 for q in range(1,Q+1):ck('Q2_nonnegative_integer',type(Gamma[q]) is int and Gamma[q]>=0);ck('Z0_checkpoints',type(theta[q]) is int and P[q]-P[q-1] in (2*G,3*G))
 C=list(accumulate(Gamma));L=lcm(*range(1,Q+1));num=sum((L//q-(L//(q+1) if q<Q else 0))*C[q] for q in range(1,Q+1));ck('B_direct_dual',num==len(E)*g*L)
 ck('node_constants',sum(c.values())==0 and all(abs(v)<=V for v in c.values()))
 starts={};ends={};betas=defaultdict(dict);cand=set()
 for e in E:
  a,b=e;up=b[1]>a[1];z=10*nl*V+10*V*(sum(a)-17);beta=(2 if up else 1)*G-z-V;betas[a][up]=beta
  ck('Z3_beta',100*beta>=58*G and 58*G>=2900*V)
  for x in sorted(D[e]|{0,V,rng.randrange(V+1)}):
   s,t,qs,qt,p,i=win(e,x);ck('Z0_endpoints',type(s) is int and type(t) is int and 0<=s<t<=theta[-1]);ck('Z1_routing',qs==owner[a] and qt==owner[b] and P[qs-1]<p<P[qs] and P[qt-1]<p+g<P[qt] and (p%g)//G==i and ((p+g)%g)//G==i);ck('Z4_margin',s-theta[qs-1]>10 and t-theta[qt-1]>10)
   key=(sum(a),i);starts[key]=min(starts.get(key,s),s);key=(sum(b),i);ends[key]=max(ends.get(key,t),t)
   if x in D[e]:ck('distinct_candidates',(s,t) not in cand);cand.add((s,t))
 for key in starts.keys()&ends.keys():ck('Z2_order',ends[key]<starts[key])
 for b in betas.values():
  if len(b)==2:ck('Z3_ratio',225*b[False]<=100*b[True]<=273*b[False])
 for it in range(12):
  Y={e:rng.randrange(V+1) for e in E};cov=coverage(win(e,x) for e,x in Y.items());net=Counter()
  for (a,b),x in Y.items():net[a]+=x;net[b]-=x
  for q in range(1,Q+1):
   a=node.get(q);ck('Q1_arbitrary_x',cov[q]==base[q]+q*net[a]);
   if a in c:ck('Q3_equivalence',(cov[q]==Gamma[q])==(net[a]==c[a]))
  ck('Q1_outside_domain',any(x not in D[e] for e,x in Y.items()))
 if X is not None:
  ck('R_witness_domains',all(x in D[e] for e,x in X.items()));W=[win(e,x) for e,x in X.items()];cov=coverage(W)
  for q in range(1,Q+1):ck('R_zero_slack',cov[q]==Gamma[q])
  ev=Counter();cap=Counter()
  for s,t,*_ in W:ev[s]+=1;ev[t]-=1
  for q in range(1,Q+1):cap[theta[q-1]]+=Gamma[q];cap[theta[q-1]+1]-=Gamma[q]
  a=b=d=f=last=0
  for t in sorted(set(ev)|set(cap)|set(theta)):
   a+=d*(t-last);b+=f*(t-last);ck('R_all_breakpoints',a<=b);d+=ev[t];f+=cap[t];last=t
 return dict(k=k,n=n,kind='YES' if X is not None else 'NO',edges=len(E),periods=Q,candidates=len(cand),T=theta[-1],checks=dict(cnt),mismatches=dict(bad))

def main():
 rows=[]
 for k in [1,2]:
  for n in [2,3,4]:
   universe=list(product(range(n),repeat=2))
   for trial in range(8):
    S={(i,j):{ab for ab in universe if rng.random()<.35} for i in range(k) for j in range(k)}
    for ij in S:
     if not S[ij]:S[ij].add(rng.choice(universe))
    if trial%2==0:
     a=[rng.randrange(n) for _ in range(k)];b=[rng.randrange(n) for _ in range(k)]
     for i,j in S:S[i,j].add((a[i],b[j]))
    elif k==2:S[0,0]={(0,b) for b in range(n)};S[0,1]={(a,b) for a in range(1,n) for b in range(n)}
    aa=sorted({a for s in S.values() for a,b in s});bb=sorted({b for s in S.values() for a,b in s});S={ij:{(aa.index(a),bb.index(b)) for a,b in s} for ij,s in S.items()}
    rows.append(check(k,max(len(aa),len(bb)),S))
 totals=Counter();bad=Counter()
 for r in rows:totals.update(r['checks']);bad.update(r['mismatches'])
 out={'seed':20261125,'instances':dict(Counter(f"k={r['k']} {r['kind']}" for r in rows)),'checks':dict(totals),'mismatches':dict(bad),'rows':rows}
 print(json.dumps({k:v for k,v in out.items() if k!='rows'},indent=2));open('results.json','w').write(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()

from itertools import combinations
from random import Random
from collections import Counter
from math import inf
rng=Random(20261121)

def ramp(a,b,t):return max(0,min(b,t)-a)
def cval(slopes,theta):
    if theta<=0:return 0
    total=0
    for r,v in enumerate(slopes):total+=v*max(0,min(theta,r+1)-r)
    return total

def check_filler(trials=2500):
 tested=0;fail=[]
 for it in range(trials):
  T=rng.randint(1,7);n=rng.randint(1,7)
  wins=[]
  for j in range(n):
   s=rng.randrange(T);e=rng.randint(s+1,T);wins.append((s,e))
  slopes=[rng.randint(0,3) for r in range(T)]
  alpha=n+1
  ellup=[(alpha*(T-e),alpha*(T-s)) for s,e in wins]
  fillers=[]
  for r,rate in enumerate(slopes):
   for h in range(alpha): fillers.extend([alpha*(T-r-1)+h]*rate)

  # evaluate all subsets for small n
  for mask in range(1<<n):
   C=[cval(slopes,r) for r in range(T+1)]
   feasible_SA=all(sum(ramp(s,e,theta) for j,(s,e) in enumerate(wins) if mask&(1<<j))<=C[theta] for theta in range(T+1))
   # Direct ordered sums of the completed loss and of the shifted benchmark.
   z=sorted([u if mask & (1<<j) else l for j,(l,u) in enumerate(ellup)]+fillers, reverse=True)
   b=sorted([l+1 for l,u in ellup]+[p+1 for p in fillers], reverse=True)
   from itertools import accumulate
   feasible_CP=all(u<=v for u,v in zip(accumulate(z),accumulate(b)))
   tested+=1
   if feasible_SA!=feasible_CP:
    fail.append((T,wins,slopes,mask,feasible_SA,feasible_CP));break
  if fail:break
 return tested,fail

def path_normal(ntrials=2500):
 # Test both closure and the induced staircase on an optimal selection.
 found=0;bad=[]
 for it in range(ntrials):
  T=rng.randint(2,8);n=rng.randint(1,9)
  wins=[(rng.randrange(T),None) for _ in range(n)]
  wins=[(s,rng.randint(s+1,T)) for s,_ in wins]
  slopes=[rng.randint(0,5) for _ in range(T)]
  objective=-1;choices=[]
  for mask in range(1<<n):
   if any(sum(ramp(s,e,t) for j,(s,e) in enumerate(wins) if mask&(1<<j))>cval(slopes,t) for t in range(T+1)):continue
   k=mask.bit_count()
   if k>objective:objective=k;choices=[mask]
   elif k==objective: choices.append(mask)
  if not choices:continue
  def closure(mask):
   # P selected dominates Q unselected => forbidden unless Q also selected
   for p,(sp,ep) in enumerate(wins):
    if not(mask>>p&1):continue
    for q,(sq,eq) in enumerate(wins):
     if mask>>q&1 or p==q:continue
     if (sp,ep)==(sq,eq):continue
     if sp<=sq and ep-sp>=eq-sq:return False
   return True
  found+=1
  def staircase(mask):
   cells=Counter(wins)
   kept=Counter(w for j,w in enumerate(wins) if mask>>j&1)
   h=-1
   for s in range(T):
    old=h
    h=max([old]+[e for a,e in kept if a==s])
    for (a,e),qty in cells.items():
     if a!=s:continue
     k=kept[a,e]
     if e>h and k:return False
     if (e<h or (e==h and old==h)) and k!=qty:return False
     if e==h and old<h and not 1<=k<=qty:return False
   return True
  if not any(closure(mask) and staircase(mask) for mask in choices):bad.append((wins,slopes,choices));break
 return found,bad
if __name__=='__main__':
 print('filler',check_filler(600))
 print('path',path_normal(2500))

def schedule_probe(trials=12000):
    checked=0
    for it in range(trials):
        T=rng.randint(1,13);n=rng.randint(1,10)
        wins=[]
        for _ in range(n):
            s=rng.randrange(T);e=rng.randrange(s+1,T+1);wins.append((s,e))
        events=sorted([(s,1) for s,e in wins]+[(e,0) for s,e in wins]);blocks=[];ends=[]
        for t,typ in events:
            if typ==1:
                if not blocks or wasend:blocks.append([])
                blocks[-1].append(t)
            else:
                if not ends or not wasend:ends.append([])
                ends[-1].append(t)
            wasend=(typ==0)
        # potential end before start earliest? No because min start <= all ends, yes
        starts=[(min(b),max(b)) for b in blocks];endblocks=[(min(b),max(b)) for b in ends]
        assert len(blocks)==len(ends)
        startblock={s:b for b,coords in enumerate(blocks,1) for s in coords}
        endblock={e:b for b,coords in enumerate(ends,1) for e in coords}
        rho=max(endblock[e]-startblock[s]+1 for s,e in wins)
        for mask in [rng.randrange(1<<n) for _ in range(8)]:
            # check only masks closed (may skip many)
            closed=True
            for p,(sp,ep) in enumerate(wins):
                if not (mask>>p&1):continue
                for q,(sq,eq) in enumerate(wins):
                    if not(mask>>q&1) and (sp,ep)!=(sq,eq) and sp<=sq and ep-sp>=eq-sq:closed=False
            if not closed:continue
            Phi=lambda c:max([e for j,(s,e) in enumerate(wins) if mask>>j&1 and s<=c],default=-1)
            for c in range(T+1):
                h=Phi(c)
                if h!=-1:
                    bc=sum(1 for a,z in starts if a<=c)
                    if endblock[h]>bc+rho-1: return checked, ('lead',wins,mask,c,h,endblock[h],bc,rho)
            for theta in range(T+1):
                h=Phi(theta-1)
                cutblock=next((b for b,(lo,hi) in enumerate(starts,1) if lo<theta<=hi),None)
                rtrue=sorted(e for j,(s,e) in enumerate(wins) if mask>>j&1 and e<theta)
                if cutblock is not None:
                    crossed=sorted(e for j,(s,e) in enumerate(wins) if mask>>j&1 and e<theta and Phi(theta-1)>=e and endblock[e]<cutblock)
                    if crossed!=rtrue:return checked,('K1',wins,mask,theta,rtrue,crossed,cutblock)
                elif h<theta:
                    crossed=sorted(e for j,(s,e) in enumerate(wins) if mask>>j&1 and e<=h)
                    if crossed!=rtrue:return checked,('K2',wins,mask,theta,rtrue,crossed)
                else:
                    cross=next(c for c in range(T+1) if Phi(c)>=theta)
                    if cross>=theta:return checked,('K3cross',wins,mask,theta,cross)
                    crossed=sorted(e for j,(s,e) in enumerate(wins) if mask>>j&1 and e<theta and Phi(cross)>=e)
                    if crossed!=rtrue:return checked,('K3',wins,mask,theta,rtrue,crossed,cross)
                    beta=sum(1 for a,z in starts if z<theta)
                    true_starts=sorted(s for j,(s,e) in enumerate(wins) if mask>>j&1 and s<theta)
                    guess_starts=sorted(s for j,(s,e) in enumerate(wins) if mask>>j&1 and startblock[s]<=beta)
                    if true_starts!=guess_starts:return checked,('G',wins,mask,theta)
            checked+=1
    return checked,[]
if __name__=='__main__':
 print('schedule',schedule_probe())

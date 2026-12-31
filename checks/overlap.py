"""Exact overlap-depth dynamic program for unit-cost full-profile CVaR certification.
Tests against exhaustive empirical top-m constraints, not against a shared hinge oracle.
Requires only Python 3; endpoints and tolerance are integers for exact arithmetic.
"""
from collections import defaultdict
from random import Random

def feasibility(ell, up, eps, keep):
    z=[up[i] if i in keep else ell[i] for i in range(len(ell))]
    a=sorted(z,reverse=True)
    b=sorted((v+eps for v in ell),reverse=True)
    p=q=0
    for u,v in zip(a,b):
        p+=u;q+=v
        if p>q:return False
    return True

def omega_dp(ell,up,eps):
    n=len(ell)
    items=[i for i in range(n) if up[i]>ell[i]]
    a={i:-up[i] for i in items}
    b={i:-ell[i] for i in items}
    # Supply comes from all N benchmark intervals; includes deterministic scenarios.
    J=[(-v-eps,-v) for v in ell if eps>0]
    events=sorted(set([a[i] for i in items]+[b[i] for i in items]+[q for seg in J for q in seg]))
    if not events:return 0, set()
    starts=defaultdict(list);ends=defaultdict(list)
    for i in items:
        starts[a[i]].append(i);ends[b[i]].append(i)
    def supply(t):
        return sum(min(max(t-l,0),r-l) for l,r in J)
    # state (kept active item mask, total number kept) -> (minimum consumption, retained witness).
    dp={(0,0):(0,0)}
    for j,t in enumerate(events):
        # Forget intervals finished at t; they remain counted in cardinality and consumption.
        nd={}
        finishmask=sum(1<<i for i in ends[t])
        for (mask,c),(cons,history) in dp.items():
            key=(mask & ~finishmask,c)
            nd[key]=min(nd.get(key,(float('inf'),0)),(cons,history))
        dp=nd
        # All choices on start are made exactly when interval starts.
        for i in starts[t]:
            nd={}
            for (mask,c),(cons,history) in dp.items():
                # query i, no added consumption
                k=(mask,c)
                nd[k]=min(nd.get(k,(float('inf'),0)),(cons,history))
                # keep i unqueried, consume its entire future interval
                k=(mask|(1<<i),c+1)
                nd[k]=min(nd.get(k,(float('inf'),0)),(cons,history|(1<<i)))
            dp=nd
        if j+1<len(events):
            dt=events[j+1]-t
            cap=supply(events[j+1])
            nd={}
            for (mask,c),(cons,history) in dp.items():
                val=cons+mask.bit_count()*dt
                if val<=cap:
                    k=(mask,c)
                    nd[k]=min(nd.get(k,(float('inf'),0)),(val,history))
            dp=nd
    best=max(c for (_,c) in dp)
    return best, {i for i in items if dp[0,best][1] & (1<<i)}

def tests():
    rng=Random(20261106)
    cases=0
    # Includes nested, shared endpoint, chain overlaps, equal intervals, eps=0, degenerate fillers.
    for family in range(5):
        for rep in range(500):
            n=rng.randrange(1,10)
            if family==0:
                L=[rng.randrange(-12,13) for _ in range(n)]
                U=[v+rng.randrange(0,13) for v in L]
            elif family==1:
                L=[-rng.randrange(1,20) for _ in range(n)]
                U=[rng.randrange(1,20) for _ in range(n)]
            elif family==2:
                L=[rng.randrange(-8,5)+i*3 for i in range(n)]
                U=[v+rng.randrange(0,8) for v in L]
            elif family==3:
                l=rng.randrange(-12,2);r=rng.randrange(3,15)
                L=[l]*n;U=[r]*n
            else:
                L=[rng.randrange(-10,10) for _ in range(n)]
                U=[v+rng.choice([0,0,1,2,4,16]) for v in L]
            ep=rng.randrange(0,12)
            Uidx=[i for i in range(n) if U[i]>L[i]]
            ans=max(mask.bit_count() for mask in range(1<<len(Uidx)) if feasibility(L,U,ep,{Uidx[j] for j in range(len(Uidx)) if mask & (1<<j)}))
            got,kept=omega_dp(L,U,ep)
            if ans!=got or len(kept)!=got or not feasibility(L,U,ep,kept):
                raise AssertionError((family,rep,L,U,ep,ans,got))
            cases+=1
    print(f'PASS {cases} independent brute-force comparisons (random, nested, chained, identical, degenerate)')

if __name__=='__main__':tests()

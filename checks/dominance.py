"""Reproducible small-instance audit for Sections 7.2 and 9.2.

Two independent seeds. Units are 1/denominator. All direct feasibility checks
use integers in these units. SciPy/HiGHS supplies numerical LP and MILP values.
"""
import csv
from itertools import combinations, accumulate
from random import Random
from pathlib import Path
import json, math, sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

SUITES = [('initial', 2026123001, 160, 10), ('second', 2026123002, 300, 11)]
TOL = 1e-7

def partition(L, U):
    """Minimum chain partition of positive widths, strongest item first."""
    d = [u-l for l,u in zip(L,U)]
    chains = []
    for i in sorted((i for i,w in enumerate(d) if w), key=lambda i:(-d[i],-U[i],i)):
        options = [(U[c[-1]],r) for r,c in enumerate(chains) if U[c[-1]] >= U[i]]
        if options:
            chains[min(options)[1]].append(i)
        else:
            chains.append([i])
    return chains

def antichain(L,U):
    ids = [i for i in range(len(L)) if U[i]>L[i]]
    d = [u-l for l,u in zip(L,U)]
    for k in range(len(ids),-1,-1):
        for S in combinations(ids,k):
            if all((d[i]-d[j])*(U[i]-U[j])<0 for i,j in combinations(S,2)):
                return k

def check_set(L,U,eps,Q):
    z = [l if i in Q else U[i] for i,l in enumerate(L)]
    return all(x<=y for x,y in zip(accumulate(sorted(z,reverse=True)),
                 accumulate(sorted((l+eps for l in L),reverse=True))))

def optimum(L,U,eps,second):
    # The first suite uses the stop-loss inequalities on B. The second
    # independently sorts the completed losses and checks all ranks.
    ids = [i for i in range(len(L)) if U[i]>L[i]]
    B = [l+eps for l in L]
    rhs = [(t,sum(max(0,b-t) for b in B)) for t in sorted(set(B))]
    for k in range(len(ids)+1):
        for Q in combinations(ids,k):
            if second:
                ok = check_set(L,U,eps,set(Q))
            else:
                z = [l if i in Q else U[i] for i,l in enumerate(L)]
                ok = all(sum(max(0,x-t) for x in z)<=b for t,b in rhs)
            if ok: return k
    raise AssertionError("full reveal infeasible")

def solve(L,U,eps,chains,sparse,integral):
    n,h = len(L),len(chains)
    if h==0: return 0., []
    B = [l+eps for l in L]
    grid = sorted(set(L+U+B))
    M = len(grid)
    firstA = n+h
    firstG = firstA+M+1
    size = firstG+M if sparse else n+h
    obj = np.zeros(size)
    obj[n:n+h] = 1.
    ub = np.full(size,np.inf)
    ub[:n] = [int(l<u) for l,u in zip(L,U)]
    ub[n:n+h] = list(map(len,chains))
    integers = np.zeros(size, dtype=int)
    integers[n:n+h] = int(integral)
    row,col,val,low,high = [],[],[],[],[]
    def add(terms,a,b):
        for j,v in terms:
            row.append(len(low)); col.append(j); val.append(float(v))
        low.append(a); high.append(b)
    for r,C in enumerate(chains):
        add([(i,1) for i in C]+[(n+r,-1)],0,0)
    if not sparse:
        for t in sorted(set(B)):
            v = sum(max(0,u-t) for u in U)-sum(max(0,b-t) for b in B)
            add([(i,max(0,u-t)-max(0,L[i]-t)) for i,u in enumerate(U)],v,np.inf)
    else:
        # Backward recurrences for mass and excess, equation (11).
        idx = {t:j for j,t in enumerate(grid)}
        mass = [[] for _ in grid]
        constant = [0]*M
        nb = [0]*M
        for i,(l,u) in enumerate(zip(L,U)):
            mass[idx[l]].append((i,-1))
            mass[idx[u]].append((i,1))
            constant[idx[u]] += 1
            nb[idx[B[i]]] += 1
        ub[firstA+M] = ub[firstG+M-1] = 0
        beta = count = 0
        for j in reversed(range(M)):
            add([(firstA+j,1),(firstA+j+1,-1)]+mass[j],constant[j],constant[j])
            if j+1<M:
                diff = grid[j+1]-grid[j]
                beta += diff*count
                add([(firstG+j,1),(firstG+j+1,-1),(firstA+j+1,-diff)],0,0)
            if nb[j]: ub[firstG+j] = min(ub[firstG+j],beta)
            count += nb[j]
    A = coo_matrix((val,(row,col)),shape=(len(low),size)).tocsc()
    result = milp(obj,integrality=integers,bounds=Bounds(np.zeros(size),ub),
                  constraints=LinearConstraint(A,low,high),options={'mip_rel_gap':0.0})
    if not result.success: raise RuntimeError(result.message)
    return float(result.fun),list(map(float,result.x[n:n+h]))

def make_case(rng,second,limit):
    n = rng.randint(1,limit)
    den = rng.choice([1,2,3,5]) if second else 1
    L,U = [],[]
    for i in range(n):
        if second and i and rng.random()<0.14:
            j=rng.randrange(i); l,u=L[j],U[j]
        else:
            l = rng.randint(-15 if second else 0,20)
            u = l+rng.randint(0,16)
        L.append(l); U.append(u)
    return L,U,rng.randint(0,8),den

def audit(L,U,eps,second):
    chains=partition(L,U)
    h=len(chains)
    if second: assert antichain(L,U)==h
    opt=optimum(L,U,eps,second)
    lp,_=solve(L,U,eps,chains,False,False)
    slp,k=solve(L,U,eps,chains,True,False)
    ip,counts=solve(L,U,eps,chains,True,True)
    def prefix(sizes):
        return {i for c,j in zip(chains,sizes) for i in c[:j]}
    assert abs(lp-slp)<TOL and slp<=opt+TOL
    assert abs(ip-opt)<TOL and all(abs(x-round(x))<TOL for x in counts)
    witness=prefix(map(round,counts))
    assert len(witness)==opt and check_set(L,U,eps,witness)
    rounded=prefix(math.ceil(x-TOL) for x in k)
    assert check_set(L,U,eps,rounded)
    assert opt<=len(rounded)<=math.ceil(slp-TOL)+max(0,h-1)
    return dict(h=h,opt=opt,dense_lp=lp,sparse_lp=slp,ip=ip,integer_set=sorted(witness),
                lp_totals=k,rounded_set=sorted(rounded),lp_gap=opt-slp,round_gap=len(rounded)-opt)

def run(out):
    stats=[]
    for name,seed,count,limit in SUITES:
        rng=Random(seed)
        rows=[]
        with (out/(name+'.jsonl')).open('w') as stream:
            for i in range(count):
                L,U,e,d=make_case(rng,name=='second',limit)
                row=dict(id=i,lower=L,upper=U,eps=e,denominator=d)
                try: row.update(audit(L,U,e,name=='second'))
                except Exception as exc: raise RuntimeError((name,row)) from exc
                print(json.dumps(row),file=stream)
                rows.append(row)
        stats.append(dict(suite=name,seed=seed,instances=count,h_min=min(r['h'] for r in rows),
                    h_max=max(r['h'] for r in rows),mismatches=0,
                    max_lp_gap=round(max(r['lp_gap'] for r in rows),6),
                    max_round_gap=max(r['round_gap'] for r in rows),
                    suboptimal=sum(r['round_gap']>0 for r in rows)))
        print(stats[-1],flush=True)
    with (out/'table3.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,list(stats[0]));w.writeheader();w.writerows(stats)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable Python assertions")
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd())

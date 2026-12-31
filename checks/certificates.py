"""Produce or check exact rational LP certificates for the Table 3 suites.

Verification uses only the Python standard library. Generation additionally
needs SciPy. All arrays use the scaled integer units in the JSONL records.
"""
import csv
from fractions import Fraction as F
from itertools import accumulate, combinations
from math import ceil, isclose
from pathlib import Path
import json
import sys

def covering(row):
    lo,up=row['lower'],row['upper']
    target=[l+row['eps'] for l in lo]
    A,R=[],[]
    for t in sorted(set(target)):
        A.append([max(0,u-t)-max(0,l-t) for l,u in zip(lo,up)])
        R.append(sum(max(0,u-t)-max(0,b-t) for u,b in zip(up,target)))
    return A,R

def issue(row):
    from scipy.optimize import linprog
    from dominance import partition
    import numpy as np
    A,R=covering(row)
    fit=linprog(np.ones(len(row['lower'])),-np.array(A),-np.array(R),bounds=(0,1),method='highs')
    if not fit.success: raise RuntimeError(fit.message)
    def rational(x): return str(F(float(x)).limit_denominator(1000000))
    return dict(id=row['id'],chains=partition(row['lower'],row['upper']),
                totals=[rational(x) for x in row['lp_totals']],
                y=[rational(-x) for x in fit.ineqlin.marginals])

def verify(row,cert):
    assert row['id']==cert['id']
    L,U=row['lower'],row['upper']
    n=len(L)
    assert n==len(U) and all(l<=u for l,u in zip(L,U))
    assert row['denominator']>0 and row['eps']>=0
    A,R=covering(row)
    y=list(map(F,cert['y']))
    assert len(y)==len(A) and all(v>=0 for v in y)
    # For any y >= 0 and A p >= R, 0 <= p <= 1, weak duality gives
    # sum(p) >= y R - sum_i max(0, (A^T y)_i - 1).
    lower=sum(v*r for v,r in zip(y,R))
    lower-=sum(max(0,sum(v*a for v,a in zip(y,col))-1) for col in zip(*A))
    chains=cert['chains']
    totals=list(map(F,cert['totals']))
    ids=[i for i in range(n) if U[i]>L[i]]
    assert sorted(i for ch in chains for i in ch)==ids
    assert len(chains)==len(totals)==row['h']==len(row['lp_totals'])
    # Verify minimality of the chain count by finding a matching antichain.
    d=[u-l for l,u in zip(L,U)]
    assert any(all((d[i]-d[j])*(U[i]-U[j])<0 for i,j in combinations(S,2))
               for S in combinations(ids,len(chains)))
    p=[F(0)]*n
    rounded=[]
    for ch,k,x in zip(chains,totals,row['lp_totals']):
        assert ch and 0<=k<=len(ch) and abs(x-float(k))<1e-7
        assert all(d[i]>=d[j] and U[i]>=U[j] for i,j in zip(ch,ch[1:]))
        for pos,i in enumerate(ch):p[i]=min(1,max(0,k-pos))
        rounded+=ch[:ceil(k)]
    assert all(sum(a*z for a,z in zip(line,p))>=r for line,r in zip(A,R))
    assert sum(p)==lower
    for key in ['dense_lp','sparse_lp']:
        assert abs(row[key]-float(lower))<1e-7
    target=list(accumulate(sorted((l+row['eps'] for l in L),reverse=True)))
    def feasible(Q):
        z=sorted((l if i in Q else U[i] for i,l in enumerate(L)),reverse=True)
        return all(x<=b for x,b in zip(accumulate(z),target))
    opt=row['opt']
    chosen=row['integer_set']
    assert opt==len(chosen)==len(set(chosen)) and set(chosen)<=set(ids)
    assert feasible(chosen) and abs(row['ip']-opt)<1e-7
    # Any smaller feasible set could be extended to cardinality opt-1.
    assert opt==0 or not any(feasible(S) for S in combinations(ids,opt-1))
    assert sorted(rounded)==row['rounded_set'] and feasible(rounded)
    assert len(rounded)<=ceil(lower)+max(0,row['h']-1)
    assert len(rounded)-opt==row['round_gap'] and abs(row['lp_gap']-float(opt-lower))<1e-7
    return opt-lower,len(rounded)-opt

def run(folder,create=False):
    if not __debug__:raise RuntimeError('Run without -O')
    with (folder/'table3.csv').open() as f: stats=list(csv.DictReader(f))
    assert [x['suite'] for x in stats]==['initial','second']
    for stat,amount in zip(stats,[160,300]):
        name=stat['suite']
        rows=[json.loads(line) for line in (folder/(name+'.jsonl')).read_text().splitlines()]
        path=folder/(name+'-certificates.jsonl')
        if create:
            certs=[issue(r) for r in rows]
        else:
            certs=[json.loads(line) for line in path.read_text().splitlines()]
        assert len(rows)==len(certs)==amount==int(stat['instances'])
        assert [r['id'] for r in rows]==list(range(amount))
        results=[verify(r,c) for r,c in zip(rows,certs)]
        gap=max(x for x,d in results)
        assert round(float(gap),6)==float(stat['max_lp_gap'])
        assert max(d for x,d in results)==int(stat['max_round_gap'])
        assert sum(d>0 for x,d in results)==int(stat['suboptimal'])
        assert min(r['h'] for r in rows)==int(stat['h_min'])
        assert max(r['h'] for r in rows)==int(stat['h_max'])
        assert int(stat['mismatches'])==0
        if create:path.write_text(''.join(json.dumps(c)+'\n' for c in certs))
        print(name,len(rows),'exact certificates verified, maximum LP gap',gap)

if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'reference'
    run(folder,create='--issue' in sys.argv[2:])

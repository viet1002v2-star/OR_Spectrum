"""Appendix D. Independent solution counting using local flow equations.

The graph and domains come from validate_c.build. The counter below sees
only edge domains and node imbalances, never a tiling or a witness.
"""
from itertools import product
from collections import Counter, defaultdict
from random import Random
from validate_c import build

def count_network(edges,constants,domains):
    out=defaultdict(list)
    incoming=defaultdict(list)
    for edge in edges:
        a,b=edge
        out[a].append(edge)
        incoming[b].append(edge)
    order=sorted(constants,key=lambda a:(sum(a),a))
    # Pre-index feasible outgoing choices by their sum.
    transitions=[]
    for node in order:
        options=defaultdict(list)
        for values in product(*(domains[e] for e in out[node])):
            options[sum(values)-constants[node]].append(values)
        transitions.append((incoming[node],out[node],options))
    assignment={}
    def dfs(t):
        if t==len(order): return 1
        ins,outs,options=transitions[t]
        val=sum(assignment[e] for e in ins)
        total=0
        for v in options.get(val,()):
            for e,x in zip(outs,v):assignment[e]=x
            total+=dfs(t+1)
        return total
    return dfs(0)

def layout():
    from test_C_layout import check
    for n in range(1,33):
        g=[sum(((i>>j)&1)*3**j for j in range((n-1).bit_length())) for i in range(n)]
        assert len(set(g))==n
        assert all(x==y or (x+y)%2 or (x+y)//2 not in g for x in g for y in g)
    for k in range(1,10):
        result=check(k)
        assert result['bound_ok'] and all(result[m]==0 for m in
                      ['bad_edges','bad_nodes','bad_ports','dangling']),result
        E,c,_,_,_=build(k,1,{z:{(0,0)} for z in product(range(k),repeat=2)})
        assert len(E)==result['edges'] and len(c)==result['nodes']
        assert all(0<=u-v<=16*k+17 and 17<=u+v<=40*k+28 for u,v in c)
        ins=Counter(b for a,b in E)
        outs=Counter(a for a,b in E)
        assert sum(ins[a]==0 for a in c)==2*k+k*k
        assert sum(outs[a]==0 for a in c)==2*k
        for a in c:
            assert 0<=ins[a]<=2 and 0<=outs[a]<=2
            if not ins[a]: assert outs[a]==2 and c[a]>0
            if not outs[a]: assert ins[a]==2 and c[a]<0
    print('layout: k=1..9, encoding: n=1..32')

def run(trials=750):
    layout()
    rng=Random(2026123004)
    counts=Counter()
    for trial in range(trials):
        k=1 if trial%3==0 else 2
        n=rng.randint(2,4) if k==1 else 2
        pairs=list(product(range(n),repeat=2))
        cells={}
        for ij in product(range(k),repeat=2):
            cells[ij]={p for p in pairs if rng.random()<0.45} or {rng.choice(pairs)}
        expected=sum(all((xs[i],xs[j+k]) in cells[i,j] for i,j in cells)
                     for xs in product(range(n),repeat=2*k))
        edges,c,domains,_,_=build(k,n,cells)
        observed=count_network(edges,c,domains)
        assert expected==observed,(cells,expected,observed)
        counts[k,expected>0]+=1
    print('GT vs LCSP:',trials,dict(counts))
    return trials
if __name__=='__main__':run()

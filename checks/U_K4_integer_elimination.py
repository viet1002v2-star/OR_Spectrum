"""Finite, proof-guided exact feasibility check for K4 from U v3.2.
No floating point. Derives cuts from the instantiated capacity rows, checks
all local coefficient identities, enumerates boundary choices and then all
remaining choices. Does not assume U or use its statement as a constraint.
This is NOT a blind solver check or proof of the general theorem.
"""
from U_K4_instance import *
from itertools import combinations, product
import json
from pathlib import Path
N=len(ivs)
def row(v):return [min(max(v-s,0),e-s) for s,e,*_ in ivs]
def ac(v):return [int(s<v<e) for s,e,*_ in ivs]
def dot(a,ids):return sum(a[i] for i in ids)
def coarse(i):return 1+(ivs[i][3]-1)*G0+p(ivs[i][4])
def sub(a,b):return [x-y for x,y in zip(a,b)]
def mul(a,c):return [x*c for x in a]
def plus(a,b):return [x+y for x,y in zip(a,b)]
def local(v,lo):return sub(sub(row(v),row(lo)),mul(ac(lo),v-lo))
def caplocal(v,lo):return C(v)-C(lo)-(v-lo)*(C(lo+1)-C(lo))
# Verify the upper bound and positive dual weights on the actual rows.
assert all(yy>0 for yy in y)
assert dual==tau
assert all(sum(yy*row(v)[i] for yy,v in zip(y,t[1:]))==1 for i in range(N))
# Equality at the checkpoints then implies equality of the adjacent slopes.
# Check local slopes from the actual numerical capacity and endpoints.
for v in t:
    assert min(abs(v-e) for e in starts+ends)>1
    l=0 if v==t[0] else C(v)-C(v-1)
    rr=0 if v==t[-1] else C(v+1)-C(v)
    assert l==rr
    assert l==dot(ac(v),K0)
# For every zone, derive exact local constraints by subtracting those rows.
# Sign +1 for a start, -1 for an end. Every zone shorter than a family.
all_mom=[0]*N
boundary_mom={}; boundary_sets={}; handoff=[]; cuts=0
for j,(lo,hi) in enumerate(zip(t,t[1:])):
    typ,wire=zt[j]; sc=j+1; kappa=sc*beta
    sig=[int(lo<s<hi)-int(lo<e<hi) for s,e,*_ in ivs]
    ids=[i for i in range(N) if sig[i]]
    assert len(ids)>0
    assert sub(ac(hi),ac(lo))==sig
    dcount=dot(sig,K0)
    exitrow=local(hi,lo); exitcap=caplocal(hi,lo)
    # Independent finite enumeration of ALL possible boundary choices.
    if typ in ('create','terminate'):
        assert len(ids)==10 and abs(dcount)==5
        assert all(sig[i]==(1 if typ=='create' else -1) for i in ids)
        assert not any(exitrow[i] for i in range(N) if i not in ids)
        admissible=[sel for sel in combinations(ids,5) if dot(exitrow,sel)==exitcap]
        assert len(admissible)==2
        labels={tuple(sorted(ivs[i][4] for i in sel)) for sel in admissible}
        assert labels=={A,B},labels
        moms={sum(sig[i]*coarse(i)**2 for i in sel) for sel in admissible}
        assert len(moms)==1
        boundary_mom[j]=moms.pop();boundary_sets[j]=admissible
    else:
        assert dcount==0
        # From the active-count equation sum(sig*x)=0 and the exit equality,
        # derive equality of the signed coarse-label sums using rounding.
        u=P[j]//L
        # affine zone mapping, continued linearly to the unit origin
        origin=t[j]+sc*(u*L-P[j])
        labels={i:coarse(i) for i in ids}
        moment1=[sig[i]*coarse(i) for i in range(N)]
        rem=sub(sub(exitrow,mul(sig,hi-origin)),mul(moment1,-kappa))
        # -kappa * moment1*x = exitcap - rem*x
        rmin=sum(min(0,v) for v in rem);rmax=sum(max(0,v) for v in rem)
        assert -kappa<exitcap-rmax<=exitcap-rmin<kappa,(j,exitcap,rmin,rmax,kappa)
        # Thus moment1*x=0 for any integral solution, without assuming U.
        # Derive coarse hinge inequalities via direct integer row rounding.
        grid=sorted(set(labels.values())); hrows=[]
        for b in grid:
            at=origin+kappa*b
            assert lo<at<hi
            h=[sig[i]*max(0,b-coarse(i)) for i in range(N)]
            raw=local(at,lo)
            err=sub(mul(h,kappa),raw)
            # kappa*h*x <= capacity + max_{x binary} err*x
            rhs=(caplocal(at,lo)+sum(max(0,v) for v in err))//kappa
            assert rhs<=0,(j,b,rhs)
            hrows.append(h);cuts+=1
        # Numerical row identity: twice trapezoid integral of all coarse
        # hinges equals signed square moment modulo the two equalities.
        trap=[0]*N
        for a,b,ha,hb in zip(grid,grid[1:],hrows,hrows[1:]):
            trap=plus(trap,mul(plus(ha,hb),b-a))
        mx=grid[-1]
        moment2=[sig[i]*coarse(i)**2 for i in range(N)]
        assert trap==plus(sub(mul(sig,mx*mx),mul(moment1,2*mx)),moment2)
        # All hrows <=0 and all weights positive, so moment2*x <=0.
        # Verify that hrows=0 plus active-count equality forces signed
        # multiplicity of every label to vanish (consecutive differences).
        for a,b,ha,hb in zip(grid,grid[1:],hrows,hrows[1:]):
            assert sub(hb,ha)==[sig[i]*(b-a) if coarse(i)<=a else 0 for i in range(N)]
        # Every coarse label in this zone has exactly one incoming and one
        # outgoing candidate; hence signed multiplicity zero equates bits.
        pairs=[]
        for b in grid:
            out=[i for i in ids if coarse(i)==b and sig[i]==1]
            inc=[i for i in ids if coarse(i)==b and sig[i]==-1]
            assert len(out)==len(inc)==1
            pairs.append((inc[0],out[0]))
        handoff.extend(pairs)
    all_mom=plus(all_mom,[sig[i]*coarse(i)**2 for i in range(N)])
# Global numerical identity on original variables; boundary contributions
# are constant and cancel. Thus each handoff moment and every hinge row
# is zero, forcing the bit equalities above. No search restrictions remain.
assert all(v==0 for v in all_mom)
assert sum(boundary_mom.values())==0
# Propagate the exact bit equalities via connected components. Verify there
# is one component per wire-label and each contains every family exactly once.
parent=list(range(N))
def root(i):
    while parent[i]!=i:
        parent[i]=parent[parent[i]];i=parent[i]
    return i
for a,b in handoff:parent[root(b)]=root(a)
components={}
for i in range(N):components.setdefault(root(i),[]).append(i)
assert len(components)==n*len(U)
for ids in components.values():
    assert len(ids)==2*m+1
    assert len({(ivs[i][3],ivs[i][4]) for i in ids})==1
    assert {ivs[i][2] for i in ids}==set(range(2*m+1))
# Enumerate every remaining assignment using ONLY the enumerated boundary
# choices and component equalities. Test the original 565 capacity rows.
creation=[boundary_sets[j] for j,(typ,_) in enumerate(zt) if typ=='create']
feasible=[]; mins=[]
for sel in product(*creation):
    roots={root(i) for group in sel for i in group}
    ids=[i for i in range(N) if root(i) in roots]
    assert len(ids)==tau
    deficit=max(lam_at(v,ids)-C(v) for v in bps)
    mins.append(deficit)
    if deficit<=0:feasible.append(ids)
print('Boundary choices checked:',len(boundary_sets)*252)
print('Rounded hinge cuts verified:',cuts)
print('Bit equalities derived:',len(handoff),'components:',len(components))
print('Remaining assignments exhaustively tested:',len(mins))
print('Feasible cardinality-180 assignments:',len(feasible))
print('Minimum max capacity violation over remaining assignments:',min(mins))
if feasible:
    print('EXACT FEASIBLE (counterexample)',feasible[0])
else:
    print('EXACT INFEASIBLE at cardinality',tau)
    witness=Path(__file__).with_name('U_K4_179_witness.json')
    if witness.exists():
        ids=json.loads(witness.read_text())['selected_indices_0_based']
        assert len(set(ids))==len(ids)==tau-1
        assert all(0<=i<N for i in ids)
        assert max(lam_at(v,ids)-C(v) for v in bps)<=0
        print('Exact witness checked:',len(ids),'OPT =',tau-1)

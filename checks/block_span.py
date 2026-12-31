"""Section 7.4. Integer block-span DP, including verified prefix guesses.

Each state keeps one representative path, retained solely for witness recovery.
With a prescribed path the same transitions can be audited using true guesses.
"""
from collections import Counter, defaultdict
from itertools import accumulate
from random import Random

ZERO = (0,0)

def plus(x,y): return x[0]+y[0],x[1]+y[1]

def aggregate(values):
    return len(values),sum(values)

def possible(values):
    totals = {ZERO}
    for s in values:
        totals |= {(q+1,z+s) for q,z in totals}
    return totals

def feasible(kept,cap):
    return all(sum(max(0,min(e,t)-s) for s,e in kept)<=v for t,v in enumerate(cap))

class Sweep:
    def __init__(self,wins,cap):
        self.T = len(cap)-1
        self.wins,self.cap = wins,cap
        self.qty = Counter(wins)
        self.columns = defaultdict(list)
        for s,e in self.qty: self.columns[s].append(e)
        # End events (0) precede starts (1) at ties.
        end,start = {},{}
        previous = None
        b = 0
        for t,typ in sorted([(s,1) for s,e in wins]+[(e,0) for s,e in wins]):
            if typ==1 and previous!=1: b+=1
            (start if typ else end)[t]=b
            previous=typ
        self.rho = max((end[e]-start[s]+1 for s,e in wins),default=0)
        self.end=end
        self.first={min(s for s in start if start[s]==j):j for j in range(1,b+1)}
        self.last={j:max(s for s in start if start[s]==j) for j in range(1,b+1)}
        self.cut={t for f,j in self.first.items() for t in range(f+1,self.last[j]+1)}
        self.beta=[sum(l<t for l in self.last.values()) for t in range(self.T+1)]
        # Reachable start sums ignoring path restrictions. Over-approximating is
        # safe because every guess is checked when its block ends.
        self.remaining={(c,j):possible([s for s,e in wins if c<s<=l])
                        for c in range(self.T+1) for j,l in self.last.items() if c<l}

    def choices(self,c,h):
        yield (h,0)
        for e in self.columns[c]:
            if e>h:
                for j in range(1,self.qty[c,e]+1): yield (e,j)

    def column(self,c,choice):
        h,j=choice
        return [(c,e) for e in self.columns[c] if e<=h
                for _ in range(j if e==h and j else self.qty[c,e])]

    def paths(self,c=0,h=-1):
        if c>self.T:
            yield ()
            return
        for choice in self.choices(c,h):
            for rest in self.paths(c+1,choice[0]): yield (choice,)+rest

    def expand(self,path):
        return [w for c,choice in enumerate(path) for w in self.column(c,choice)]

    def allowed(self,t,A,R):
        return t*(A[0]-R[0])-A[1]+R[1]<=self.cap[t]

    def solve(self,forced=None):
        # State (height, Aproc, Rold, Rb, Gb). The layer fixes the column.
        states={(-1,ZERO,ZERO,(),()):()}
        bc=0
        if forced is not None:
            exact=self.expand(forced)
            truth={j:aggregate([s for s,e in exact if s<=l]) for j,l in self.last.items()}
        for c in range(self.T+1):
            if c in self.first: bc=self.first[c]
            new={}
            for (h,A,old,rows,guesses),path in states.items():
                R=dict(rows)
                if c in self.first: old=plus(old,R.pop(bc-1,ZERO))
                if c in self.cut:  # K1
                    if not self.allowed(c,A,old): continue
                elif h<c:  # K2
                    total=old
                    for agg in R.values(): total=plus(total,agg)
                    if not self.allowed(c,A,total): continue
                for choice in self.choices(c,h):
                    if forced is not None and forced[c]!=choice: continue
                    top,corner=choice
                    if top>=0: assert self.end[top]<=bc+self.rho-1
                    count=len(self.column(c,choice))
                    starts=plus(A,(count,c*count))
                    local=R.copy()
                    pending=[dict(guesses)]
                    total=old
                    for agg in local.values(): total=plus(total,agg)
                    for r in range(max(1,h+1),top+1):
                        if r>c and r not in self.cut: # K3, before adding row r
                            b=self.beta[r]
                            if not b or self.last[b]<=c:
                                if not self.allowed(r,starts,total): pending=[];break
                            else:
                                branches=[]
                                for guess in pending:
                                    if b in guess: opts=(guess[b],)
                                    elif forced is not None: opts=(truth[b],)
                                    else: opts=(plus(starts,v) for v in self.remaining[c,b])
                                    for value in opts:
                                        if self.allowed(r,value,total):
                                            branches.append({**guess,b:value})
                                pending=branches
                                if not pending:break
                        row=sum(q for (s,e),q in self.qty.items() if e==r and s>=c)
                        if r==top: row-=self.qty[c,r]-corner
                        if r<=c: assert row==0
                        if row:
                            b=self.end[r]
                            assert b>=bc
                            local[b]=plus(local.get(b,ZERO),(row,row*r))
                            total=plus(total,(row,row*r))
                    for guess in pending:
                        assert len(set(local)|set(guess))<=self.rho
                        if self.last.get(bc)==c and bc in guess and guess.pop(bc)!=starts:continue
                        key=(top,starts,old,tuple(sorted(local.items())),tuple(sorted(guess.items())))
                        new.setdefault(key,path+(choice,))
            states=new
        if not states: return -1,[]
        assert all(not key[-1] for key in states)
        key=max(states,key=lambda x:x[1][0])
        kept=self.expand(states[key])
        assert len(kept)==key[1][0] and feasible(kept,self.cap)
        return len(kept),kept

def run(trials=2100):
    rng=Random(2026123003)
    total=allpaths=truth_cases=0
    spans=Counter()
    while total<trials:
        T=rng.randint(1,10)
        wins=[]
        for _ in range(rng.randint(1,8)):
            s=rng.randrange(T)
            wins.append((s,rng.randint(s+1,T)))
        cap=list(accumulate([rng.randrange(5) for _ in range(T)],initial=0))
        dp=Sweep(wins,cap)
        if dp.rho>4:continue
        spans[dp.rho]+=1
        optimum=max(mask.bit_count() for mask in range(1<<len(wins))
                    if feasible([w for j,w in enumerate(wins) if mask>>j&1],cap))
        got,_=dp.solve()
        assert got==optimum,(total,wins,cap,got,optimum)
        if total%5==0:
            truth_cases+=1
            for path in dp.paths():
                kept=dp.expand(path)
                ans,_=dp.solve(path)
                assert ans==(len(kept) if feasible(kept,cap) else -1),(wins,cap,path)
                allpaths+=1
        total+=1
    print("block span:",total,"instances,",truth_cases,"all-path cases,",allpaths,
          "paths, span distribution",dict(spans))
    return total,truth_cases,allpaths

if __name__=='__main__':run()

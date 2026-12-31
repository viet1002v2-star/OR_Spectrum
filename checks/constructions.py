"""Regenerate the computational checks in Table 4. Run from a fresh output directory."""
import csv,json,subprocess,sys
from itertools import combinations
from pathlib import Path
import grid, block_span, test_U_yes as u, test_filler_P as p

HERE=Path(__file__).resolve().parent

def command(args,log):
    print('Running',Path(args[0]).name,Path(str(args[1])).name if len(args)>1 else '',flush=True)
    proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    Path(log).write_text(proc.stdout)
    if proc.returncode:raise RuntimeError(proc.stdout)
    return proc.stdout

def run(weighted):
    table=[]
    def record(name,n,description):
        table.append([name,n,description,'passed'])
        print(name,n,description,flush=True)
    p.rng.seed(20261121)
    subsets,errors=p.check_filler(600)
    assert not errors and subsets==22324,(subsets,errors)
    record('6.8',600,f'{subsets} subsets')
    trials,truth,paths=block_span.run()
    assert trials==2100 and truth==420
    record('7.8',trials,f'{truth} all-path checks ({paths} paths)')
    count,errors=p.path_normal(2500)
    assert count==2500 and not errors
    record('7.10',count,'optimal staircase')
    count,errors=p.schedule_probe()
    assert count==38843 and not errors
    record('7.11 and 7.12',count,'schedule configurations')
    labels=list(combinations(u.U,5))
    assert len(labels)==252
    for group in labels:
        intended=list(group) in (u.A,u.B)
        assert (sum(group)==45 and sum(x*x for x in group)==625)==intended
        assert (sum(1166*x+x*x for x in group)==53095)==intended
    record('C.1',len(labels),'five-element subsets')
    instances=[(3,[(1,2,3)],v) for v in [(1,0,0),(0,1,0),(0,0,1)]]
    instances.append((4,[(1,2,3),(1,2,4),(1,3,4)],(1,0,0,0)))
    for args in instances:
        result=u.audit(*args)
        assert result['max_checkpoint_gap']==0 and result['min_gap'][0]>=0
        assert result['dual']==result['target']
    record('8.2 yes',len(instances),'zero slack at all checkpoints')
    report=command([sys.executable,HERE/'U_K4_integer_elimination.py'],'four_clause.log')
    assert 'Exact witness checked: 179 OPT = 179' in report
    assert 'EXACT INFEASIBLE at cardinality 180' in report
    record('8.2 no',1,'OPT=179')
    n=grid.run()
    record('D.2 and D.4',9,'k through 9 and encoding sizes through 32')
    record('D.5',n,'GT and LCSP solution counts')
    command([sys.executable,HERE/'validate_c.py'],'realization.log')
    data=json.loads(Path('results.json').read_text())
    assert not any(data['mismatches'].values())
    assert len(data['rows'])==48 and data['instances']=={'k=1 YES':24,'k=2 YES':12,'k=2 NO':12}
    assert data['checks']['Z0_endpoints']==88529
    assert data['checks']['Q1_outside_domain']==576
    assert data['checks']['B_direct_dual']==48
    assert data['checks']['R_witness_domains']==36
    record('D.6',48,'88529 window checks')
    record('D.7',48,'576 value vectors')
    record('D.8',48,'12 negative instances')
    record('D.10',36,'witnesses at all breakpoints')
    weighted_log=command([weighted],'weighted.log')
    for m,n in [(2,60),(3,27)]:
        assert f'm={m} instances={n} ' in weighted_log
        record('8.6',n,f'm={m}')
    with open('table4.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['result','count','check','status'])
        w.writerows(table)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions')
    run(Path(sys.argv[1]).resolve())

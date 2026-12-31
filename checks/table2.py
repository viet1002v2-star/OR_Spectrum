"""Compute Table 2 from instance-level records. No external dependencies."""
from csv import DictReader,writer
from pathlib import Path
from collections import Counter,defaultdict
from statistics import median

def records(file):
    with file.open(newline='') as f:
        return list(DictReader(f))

def validation(file,trials):
    rows=records(file)
    grouped=Counter(r['problem'] for r in rows)
    assert grouped=={'finite_q':trials,'profile':trials,'one_level_general':trials}
    assert len({(r['problem'],r['trial']) for r in rows})==3*trials
    assert all(r['match']=='1' and r['opt']==r['alg'] for r in rows)
    print(f"{len(rows)} exactness comparisons, zero mismatches")

def check_rows(measured,archived,partial=False):
    # Ignore machine-dependent timing fields. Check every deterministic column.
    for name in ['scaling.csv','general.csv']:
        base={(x['N'],x['inst']):x for x in records(archived/name)}
        seen=set()
        for row in records(measured/name):
            key=row['N'],row['inst']
            assert key not in seen and key in base
            seen.add(key)
            assert row.keys()==base[key].keys()
            for field,value in row.items():
                if not field.endswith('_ms'):
                    assert base[key][field]==value, (name,key,field,base[key][field],value)
        assert seen and (partial or seen==set(base))
        print(name,len(seen),'records agree on all non-time fields')

def summarize(data,out,archive=False):
    group,gen=defaultdict(list),defaultdict(list)
    for row in records(data/'scaling.csv'):
        group[int(row['N'])].append(row)
        for tag in ['q1','q3','prof']:
            x,y=int(row[tag+'_x']),int(row[tag+'_y'])
            assert x>0 and y>0 and x+y==int(row[tag+'_k'])
            assert int(row[tag+'_calls'])<=1+int(row['n1'])+int(row['n2'])
    for row in records(data/'general.csv'): gen[int(row['N'])].append(row)
    assert sorted(group)==sorted(gen) and group
    if archive: assert sorted(group)==[1000,10000,100000,300000,1000000]
    with out.open('w',newline='') as f:
        w=writer(f)
        w.writerow(['N','q3_size','q3_calls','q3_seconds','profile_size','profile_calls',
                    'profile_seconds','one_factor_seconds','one_general_seconds'])
        for n in sorted(group):
            R,G=group[n],gen[n]
            assert len(R)==len(G) and (not archive or len(R)==3)
            assert len(R)==len({r['inst'] for r in R})==len({r['inst'] for r in G})
            def med(key):return median(int(r[key]) for r in R)
            def seconds(rows,*keys):
                return median(sum(float(r[k]) for k in keys) for r in rows)/1000
            t=seconds(R,'prof_ms','prof_grid_ms')
            line=[n,med('q3_k'),med('q3_calls'),format(seconds(R,'q3_ms'),'.3f'),
                  med('prof_k'),med('prof_calls'),format(t,'.2f' if t>=10 else '.3f'),
                  format(seconds(R,'q1_descent_ms'),'.3f'),format(seconds(G,'descent_ms'),'.3f')]
            print(*line)
            w.writerow(line)

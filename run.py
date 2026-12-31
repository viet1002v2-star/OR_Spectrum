#!/usr/bin/env python3
"""Reproduce the computational study. Run with --help for independent stages."""
from pathlib import Path
import argparse
import csv
import hashlib
import os
import platform
import shutil
import subprocess
import sys

sys.dont_write_bytecode=True
from checks.table2 import summarize, validation, check_rows

ROOT=Path(__file__).resolve().parent
ARCH=ROOT/'data'/'table2'
REF=ROOT/'reference'
SIZES='1000,10000,100000,300000,1000000'
CXX=os.environ.get('CXX','g++')
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',
         PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0',PIECES='4',ASYM='1',VALLEYQ='0.5',RHO='0.25')
ENV.pop('PYTHONOPTIMIZE',None)

def integrity():
    for item in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest,name=item.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(f'Changed or damaged input: {name}')
    print('Input checksums verified.')

def compare_csv(a,b):
    with a.open(newline='') as f, b.open(newline='') as g:
        return list(csv.reader(f))==list(csv.reader(g))

def launch(out,log,cmd,marker=None):
    print('Running',log,flush=True)
    with (out/log).open('w') as f:
        rc=subprocess.run(cmd,cwd=out,env=ENV,stdout=f,stderr=subprocess.STDOUT).returncode
    msg=(out/log).read_text(errors='replace')
    if rc!=0 or (marker and marker not in msg):
        raise RuntimeError(f'{log} failed (status {rc})\n{msg[-1900:]}')
    print(msg.strip().splitlines()[-1] if msg.strip() else 'Completed',flush=True)
    return msg

def compile_one(out,name):
    exe=out/name
    flags=['-std=c++20','-O3','-Wall','-Wextra','-I',ROOT/'cpp/include']
    if name!='weighted': flags+=['-DNDEBUG']
    if name=='hull_audit':flags+=['-DCVAR_HULL_AUDIT']
    launch(out,name+'.build.log',[CXX,*flags,ROOT/'cpp/src'/(name+'.cpp'),'-o',exe])
    return exe

def archived(out):
    validation(ARCH/'validation.csv',10000)
    summarize(ARCH,out/'table2-archive.csv',archive=True)
    assert compare_csv(REF/'table2.csv',out/'table2-archive.csv')
    print('Archived measurements reproduce Table 2.')
    launch(out,'reference-certificates.log',[sys.executable,ROOT/'checks/certificates.py',REF])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',nargs='?',default='check',
        choices=['archived','check','table2','table3','table4','gates','lean','full'],
        help='check: short C++ run and all of Tables 3 and 4. full: all computational runs except Lean.')
    p.add_argument('--out',type=Path,help='New or empty output directory. Defaults to runs/STAGE with a unique suffix.')
    args=p.parse_args()
    if not __debug__:raise RuntimeError('Python assertions are required')
    integrity()
    mode=args.stage
    out=args.out
    if not out:
        out=ROOT/'runs'/mode
        i=0
        while out.exists():
            i+=1
            out=ROOT/'runs'/f'{mode}-{i}'
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()):raise ValueError(f'Output directory must be empty: {out}')
    print('Output:',out,flush=True)
    info=[platform.system()+' '+platform.machine(),'Python '+platform.python_version()]
    if mode in ('table2','table4','gates','check','full'):
        info.append(subprocess.check_output([CXX,'--version'],text=True).splitlines()[0])
    if mode in ('table3','check','full'):
        import numpy,scipy
        info+=['NumPy '+numpy.__version__,'SciPy '+scipy.__version__]
    (out/'environment.txt').write_text('\n'.join(info)+'\n')
    if mode=='lean':
        if not shutil.which('lake') or not shutil.which('lean'):
            raise RuntimeError('Install Lean with Lake and the version in lean/lean-toolchain.')
        shutil.copytree(ROOT/'lean',out/'lean')
        launch(out,'lean.log',['bash',out/'lean/check.sh'],'LEAN CHECK DONE')
    if mode in ('archived','table2','full','check'):archived(out)
    if mode in ('table2','full','check'):
        quick=mode=='check'
        exe=compile_one(out,'paper_tables')
        trials=100 if quick else 10000
        sizes='1000' if quick else SIZES
        reps=['1','1','0'] if quick else ['3','3','1']
        msg=launch(out,'validation.log',[exe,'validate','validation.csv',str(trials)])
        validation(out/'validation.csv',trials)
        if not quick:
            assert 'checks=501655 violations=0' in msg
            assert compare_csv(ARCH/'validation.csv',out/'validation.csv')
        for action,file in [('scale','scaling.csv'),('general','general.csv')]:
            launch(out,action+'.log',[exe,action,file,sizes,*reps])
        check_rows(out,ARCH,partial=quick)
        summarize(out,out/'table2-local.csv')
    if mode in ('gates','full','check'):
        quick=mode=='check'
        if not quick:
            for name in ('cvar_gates_v02','cvar_gates_v05'):
                launch(out,name+'.log',[compile_one(out,name)],'GATES GREEN')
            launch(out,'exhaustive.log',[compile_one(out,'exhaustive_small'),'7','0','6','enumeration'],
                   'one_tail_descent_crosschecks=3654620 library_mismatches=0')
        fuzz=['2000','500','20260928','100'] if quick else ['500000','100000','20260928','20000']
        launch(out,'fuzz.log',[compile_one(out,'hull_fuzz'),*fuzz],'HULL FUZZ GREEN')
        audit=['1000','8','1000','1'] if quick else ['1000000','20',SIZES,'3']
        launch(out,'audit.log',[compile_one(out,'hull_audit'),'.',ARCH/'scaling.csv',*audit],
               'HULL AUDIT GREEN')
    if mode in ('table3','check','full'):
        launch(out,'dominance.log',[sys.executable,ROOT/'checks/dominance.py'])
        launch(out,'certificates.log',[sys.executable,ROOT/'checks/certificates.py',out,'--issue'])
        launch(out,'overlap.log',[sys.executable,ROOT/'checks/overlap.py'],'PASS 2500')
        if not compare_csv(REF/'table3.csv',out/'table3.csv'):
            raise RuntimeError('Table 3 differs. Check the solver versions and inspect the JSONL witnesses for LP ties.')
    if mode in ('table4','check','full'):
        exe=compile_one(out,'weighted')
        launch(out,'constructions.log',[sys.executable,ROOT/'checks/constructions.py',exe])
        assert compare_csv(REF/'table4.csv',out/'table4.csv')
    print(f'Completed {mode}. See {out}')

if __name__=='__main__': main()

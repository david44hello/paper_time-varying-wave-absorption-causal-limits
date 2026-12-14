#!/usr/bin/env python3
"""Reproduce analytical and physical controls, December 2026."""
# version 1.10 - Compare model names as labels and reserve numerical enclosures for measured quantities.
import argparse
import json
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path


def tasks():
    return ['bounds','gram','active','numerical','models','phase_grid']


def run_task(name,folder):
    """A finite, isolated checkpoint per independent calculation."""
    import importlib
    target=folder/(name+'.json')
    if target.is_file():
        json.loads(target.read_text())
        return name+' resumed'
    stage=target.with_suffix('.part')
    sys.argv=[name+'.py','--out',str(stage)]
    if name=='models':
        import models
        stage.write_text(json.dumps(models.study('cpu'),indent=2,sort_keys=True,allow_nan=False)+'\n')
    else:
        importlib.import_module(name).main()
    stage.replace(target)
    return name+' complete'


def compare(expected,actual,label):
    if isinstance(expected,dict):
        assert expected.keys()==actual.keys(),label
        for key,value in expected.items():
            # Do not compare an arbitrary argmax index on a flat, static response.
            if expected.get('depth')==0 and key in ('max_phase','positive_argument_rad','best_band_phase','mod_index'):
                continue
            compare(value,actual[key],label+'/'+key)
    elif isinstance(expected,list):
        assert len(expected)==len(actual),label
        for index,(left,right) in enumerate(zip(expected,actual)):
            compare(left,right,label+'/'+str(index))
    elif isinstance(expected,str) and expected.startswith('['):
        from flint import arb,ctx
        ctx.prec=256
        left,right=arb(expected),arb(actual)
        # Finite quadrature uses the platform's rounded nodes; allow small library differences.
        tol=1.e-8 if label.startswith('phase_grid/') else 1.e-19
        assert right.is_finite() and right.rad()<arb(tol) and abs(left-right)<tol*(1+abs(left)),label
    elif isinstance(expected,float):
        assert math.isclose(expected,actual,abs_tol=2.e-8,rel_tol=2.e-8),label
    else:
        assert expected==actual,label


def verify(folder):
    reference=Path(__file__).resolve().parent/'reference'
    for name in tasks():
        expected=json.loads((reference/(name+'.json')).read_text())
        actual=json.loads((folder/(name+'.json')).read_text())
        compare(expected,actual,name)
        print(name,'matches',flush=True)


def execute(folder,jobs):
    folder.mkdir(parents=True,exist_ok=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        futures=[pool.submit(run_task,job,folder) for job in tasks()]
        for future in as_completed(futures):
            print(future.result(),flush=True)


def main():
    if not __debug__:
        raise RuntimeError('This suite requires Python assertions')
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    if not 1<=args.jobs<=32:
        parser.error('choose 1 to 32 workers')
    for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
        os.environ[key]='1'
    if args.test:
        import bounds,gram,active,phase_grid,models,numerical
        from flint import ctx,arb
        ctx.prec=256
        assert bounds.deadline(arb('.65'),arb(4),3)<3
        assert bounds.deadline(arb('.66'),arb(4),3)>3
        assert active.circuit(3)['positive_zeros']==2
        assert gram.witness()['mode_lower']
        assert phase_grid.evaluate(1000,8,8)['minimum']
        assert models.model(True,0.,8,8,16,'cpu')['net'][1]<.81
        assert numerical.gaussian_bound()['passive_absorption_ceiling']<.66
        print('smoke checks passed')
        return
    if not args.generate and args.out.exists():
        parser.error('use a fresh output folder to avoid reusing prior results')
    execute(args.out,args.jobs)
    if not args.generate:
        verify(args.out)


if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Certified evaluation of specified finite quadrature sums. December 2026."""
# version 1.00 - All harmonic inputs of the filled band, ball arithmetic for 512 phases.
import argparse
import json
from functools import lru_cache
from pathlib import Path
from flint import arb, acb, ctx
from scipy.special import roots_legendre


def row(freq):
    delay=acb(0,-arb.pi()*freq).exp()
    even,odd=(1-delay)/2,(1+delay)/2
    first=(2+even*odd).sqrt()
    second=(2+arb(9)/25*even*odd).sqrt()
    center=2*even*(1+odd)/(first*second)
    one=-arb(8)/5*even*odd/(second*(first+second))
    return center-1,one,center*(first-second)/(first+second)


def argument(frequency,delta):
    absolute=abs(frequency)
    if absolute<delta or absolute>1+2*delta:
        return acb(0)
    if absolute<2*delta:
        carrier,first,_=row(frequency)
        return 5*first/(2*carrier)
    offset=abs(absolute-1)
    if offset>delta and offset<2*delta:
        index=int((8*(1-delta/offset)).floor().unique_fmpz())
        return acb(0,1)**(index if frequency>0 else -index)
    return acb(1)


def mesh(delta,order):
    cuts=[8*delta/(8-index) for index in range(5)]
    nodes,weights=roots_legendre(order)
    # Split all spectral jumps, including the central hole in the shifted low band.
    rising=[2*delta*((arb(1)/2)/(2*delta))**(arb(index)/12) for index in range(1,12)]
    lower=cuts+rising
    edges=lower+[arb(1)/2]+[1-point for point in reversed(lower)]+[arb(1)]+[1+point for point in cuts]
    for start,end in zip(edges[:-1],edges[1:]):
        half=(end-start)/2
        for node,weight in zip(nodes,weights):
            frequency=start+half*(1+arb(float(node)))
            yield frequency,half*arb(float(weight))/(frequency**2*arb.pi()**2)


@lru_cache(maxsize=8)
def factors(count):
    return [tuple(acb(0,2*arb.pi()*index*shift/count).exp() for shift in (-2,-1,0,1,2))
            for index in range(count)]


def evaluate(scale,order,count):
    total=[arb(0) for _ in range(count)]
    average_power=arb(0)
    baseline=arb(0)
    delta=1/arb(scale)
    grid=factors(count)
    for frequency,weight in mesh(delta,order):
        transfer=row(frequency)
        base=argument(frequency,delta)
        mixed=[transfer[abs(shift)]*argument(frequency+shift,delta)/base for shift in (-2,-1,0,1,2)]
        nonzero=[(index,value) for index,value in enumerate(mixed) if not value.is_zero()]
        baseline-=2*weight*abs(transfer[0]).log()
        average_power-=weight*sum(abs(value)**2 for _,value in nonzero).log()
        for index,rotations in enumerate(grid):
            response=sum(value*rotations[pos] for pos,value in nonzero)
            total[index]-=weight*(response.real**2+response.imag**2).log()
    assert all(value.is_finite() and value.rad()<arb('1e-40') for value in total)
    fmt=lambda number:number.str(18,radius=True)
    return dict(scale=scale,order=order,count=count,static_carrier=fmt(baseline),
                power_first=fmt(average_power),minimum=fmt(min(total)),maximum=fmt(max(total)),
                mean=fmt(sum(total)/count),scores=list(map(fmt,total)))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    ctx.prec=256
    rows=[]
    for scale in (1000,arb(10000)/3):
        for order in ((12,) if opts.test else (48,96)):
            record=evaluate(scale,order,16 if opts.test else 512)
            record['scale']=str(scale)
            print({key:value for key,value in record.items() if key!='scores'},flush=True)
            rows.append(record)
    if opts.out:
        opts.out.write_text(json.dumps(rows,indent=2,sort_keys=True)+'\n')
    elif not opts.test:
        parser.error('provide --test or --out FILE')


if __name__=='__main__':
    main()

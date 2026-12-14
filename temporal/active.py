#!/usr/bin/env python3
"""Verified rational circuit pole/zero sums and exact delay controls. December 2026."""
# version 1.00 - Certify finite truncations directly with complex ball eigenvalue enclosures.
import argparse
import json
from pathlib import Path
from flint import acb, acb_mat, arb, ctx
from bounds import digits


def matrices(order):
    side=2*order+1
    cap=acb_mat([[1 if row==col else arb(3)/10 if abs(row-col)==1 else 0
                  for col in range(side)] for row in range(side)])
    voltage=cap.inv()
    state=acb_mat(2*side,2*side)
    for row in range(side):
        for col in range(side):
            state[row,col]=-arb(101)/100*voltage[row,col]
            state[row+side,col]=voltage[row,col]
        state[row,row+side]=-1
        shift=acb(0,-2*(row-order))
        state[row,row]+=shift
        state[row+side,row+side]=shift
    zero=acb_mat(state)
    for col in range(side):
        zero[order,col]+=2*voltage[order,col]
    return state,zero


def circuit(order):
    state,zero=matrices(order)
    poles=state.eig()
    zeros=zero.eig()
    assert len(poles)==len(zeros)==4*order+2
    assert all(root.real<0 for root in poles)
    assert all(root.real<0 or root.real>0 for root in zeros)
    inverse_poles=[(1/root).real for root in poles]
    inverse_zeros=[(1/root).real for root in zeros]
    slope=(sum(inverse_zeros)-sum(inverse_poles))/2
    integral=(sum(map(abs,inverse_poles))-sum(map(abs,inverse_zeros)))/2
    correction=sum(val for val in inverse_zeros if val>0)
    residual=integral+correction-1
    assert slope.contains(1) and abs(residual)<arb('1e-30')
    return dict(order=order,abscissa_max=digits(max(root.real for root in poles)),
                positive_zeros=sum(val>0 for val in inverse_zeros),tau=digits(slope),
                signed=digits(integral),correction=digits(correction),abs_residual=digits(abs(residual)))


def slab():
    result=[]
    for width in (arb(4)/5,arb(8)/5,arb(12)/5):
        depth=arb(1)/2
        mean=width*(1+depth**2/2)
        effective=width+depth**2*(2*width).sin()/4
        reciprocal=1/(1-depth**2).sqrt()
        variation=2*depth**2*width.sin()**2*(reciprocal-(2*width).cos()*
                  (2*(reciprocal-1)/depth**2-reciprocal))
        assert effective<mean and variation>0
        result.append(dict(width=float(width),tau=digits(effective),mean=digits(mean),
                           dc_sideband_norm=digits(variation.sqrt())))
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    ctx.prec=256
    rows=[]
    for order in ((3,8) if opts.test else (3,8,16,26)):
        rows.append(circuit(order))
        print(rows[-1],flush=True)
    if opts.out:
        opts.out.write_text(json.dumps(dict(slab=slab(),circuit=rows),indent=2,sort_keys=True)+'\n')
    elif opts.test:
        print(slab())
    else:
        parser.error('provide --test or --out FILE')


if __name__=='__main__':
    main()

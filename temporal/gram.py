#!/usr/bin/env python3
"""Exact interval checks for RC transmission. December 2026."""
# version 1.00 - Piecewise constant coupling, trace determinant and orthonormal pulse-bin controls.
import argparse
import json
from pathlib import Path
from flint import arb, acb_mat, ctx
from bounds import angle_times,bracket,deadline,digits


def gram_budget(slots):
    exponent=arb(0)
    integral=arb(0)
    for duration,cap in slots:
        rate=2*(1-cap)
        integral+=exponent.exp()*(duration if cap==1 else (rate*duration).expm1()/rate)
        exponent+=duration*rate
    return 2*sum(length for length,_ in slots)-(1+2*integral).log()


def expand(slots,repeat):
    return [(duration/repeat,rate) for duration,rate in slots for _ in range(repeat)]


def compression(slots):
    """Average exact solution on each cell for every driven cell of unit L2 norm."""
    excited=[pos for pos,(_,cap) in enumerate(slots) if cap>0]
    matrix=acb_mat(len(slots),len(excited))
    for col,origin in enumerate(excited):
        state=arb(0)
        for row in range(origin,len(slots)):
            length,cap=slots[row]
            rate=1+cap
            decay=(-rate*length).exp()
            factor=(1-decay)/rate
            forcing=(2*cap/length).sqrt() if row==origin else arb(0)
            average=state*factor+forcing*(length-factor)/rate
            matrix[row,col]=(arb(2)/length).sqrt()*average
            state=decay*state+factor*forcing
    return matrix.transpose()*matrix


def certify(slots):
    budget=gram_budget(slots)
    assert budget<6
    omega=2*arb.pi()/3
    gram=compression(slots)
    identity=acb_mat([[int(row==col) for col in range(gram.ncols())] for row in range(gram.nrows())])
    projected=-(identity-gram).det().real.log()
    spectrum=sorted((value.real for value in gram.eig()),key=float,reverse=True)
    assert spectrum[0]<1 and spectrum[-1]>0 and 0<projected<budget
    assert sum(-(1-val).log() for val in spectrum).overlaps(projected)
    return dict(budget=digits(budget),fourier_zone=digits(omega*budget),compressed=digits(projected),
                cells=len(slots),powers=[digits(val) for val in spectrum[:5]])


def witness():
    eps=arb(1)/1000
    targets=[arb(3)/4,arb(1)/2,arb(1)/4]
    slots=[]
    for target in targets:
        charge=eps**(-2)
        stop=-(1-target).log()/2
        slots.extend([(eps,charge),(stop,arb(0))])
    length=3-sum(duration for duration,_ in slots)
    assert length>0
    slots.insert(0,(length,arb(0)))
    # Disjoint matched charge envelopes and normalized free releases yield
    # a bidiagonally decaying 3x3 witness independent of time-cell projection.
    matrix=acb_mat(3,3)
    charge_norm=(charge/(1+charge)*(1-(-2*(1+charge)*eps).exp())).sqrt()
    for col in range(3):
        amplitude=charge_norm
        for row in range(col,3):
            matrix[row,col]=amplitude*targets[row].sqrt()
            amplitude*=(1-targets[row]).sqrt()*(-(1+charge)*eps).exp()
    lower=sorted((val.real for val in (matrix.transpose()*matrix).eig()),key=float,reverse=True)
    budget=gram_budget(slots)
    leftover=budget+sum((1-val).log() for val in lower)
    assert 0<leftover<arb('.01')
    distance=sum(abs(lower[pos]-targets[pos]) for pos in range(3))+leftover
    return dict(epsilon=digits(eps),mode_lower=[digits(val) for val in lower],
                exact_budget=digits(budget),l1_error_upper=digits(distance))


def rows():
    cap=arb(4)
    power=bracket(lambda val:deadline(val,cap,3)-3,arb(0),arb(1),145)
    first,extra,off=angle_times(power,cap)
    slots=[(first,cap),(off,arb(0))]+[(first+extra,cap),(off,arb(0))]*2
    assert sum(duration for duration,_ in slots).contains(3)
    cases={'bounded':certify(expand(slots,8)),'constant':certify(expand([(arb(3),cap)],32))}
    cases['closure']=witness()
    cases['equal_rate']=digits(6-arb(7).log())
    cases['prescribed_relative_deficit_upper']=digits((1-(-arb(6)).exp())*arb('1e-8')/3)
    return cases


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    options=parser.parse_args()
    ctx.prec=256
    data=rows()
    if options.test:
        print(data)
    elif options.out:
        options.out.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    else:
        parser.error('provide --test or --out FILE')


if __name__=='__main__':
    main()

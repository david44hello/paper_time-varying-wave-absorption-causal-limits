#!/usr/bin/env python3
"""Time-domain matching and wave inequalities. Supplement, December 2026."""
# version 1.00 - Ball arithmetic for analytic inequalities, exact bounded-control optima and controls.
import argparse
import json
from pathlib import Path
from flint import arb, ctx


def digits(value):
    """Store a decimal enclosure with an explicit rounding radius."""
    return value.str(26, radius=True)


def angle_times(power, cap):
    """alpha=1, lam=1/p. Primitive after y=2w-(1+K)."""
    lam = 1/power
    delta = 4*cap*lam-(1+cap)**2
    start = -(1+cap)
    end = 2*lam-(1+cap)
    if delta>0:
        root = delta.sqrt()
        def primitive(arg):
            return ((arg/root).atan()+arb.pi()/2)/root
    elif delta<0:
        root = (-delta).sqrt()
        assert end < -root
        def primitive(arg):
            return ((arg-root)/(arg+root)).log()/(2*root)
    else:
        assert end < 0
        # Near a repeated root use the s=0 primitive with a rigorous geometric remainder.
        def primitive(arg):
            ratio = abs(delta)/(arg*arg)
            assert ratio < arb('.01')
            return -1/arg + arb(0,2*ratio/abs(arg))
    minus = primitive(start)
    plus = primitive(end)-minus
    off = -(1-power).log()/2
    return plus,minus,off


def deadline(power, cap, index):
    plus,minus,off = angle_times(power,cap)
    return index*(plus+off)+(index-1)*minus


def bracket(function, left, right, steps):
    """Return a sign-tested bracket for an increasing function."""
    for _ in range(steps):
        middle = (left+right)/2
        value = function(middle)
        if value>0:
            right = middle
        elif value<0:
            left = middle
        else:
            raise ArithmeticError('ambiguous midpoint')
    assert function(left)<0 and function(right)>0
    return left.union(right)


def optima():
    rows=[]
    for cap in map(arb,['.5','1','2','4','10','40','10000']):
        ceiling = 4*cap/(1+cap)**2 if cap<1 else arb(1)
        for index in range(1,6):
            power = bracket(lambda val: deadline(val,cap,index)-3,arb(0),ceiling,145)
            plus,minus,off = angle_times(power,cap)
            bound = 1-(-arb(6)/index).exp()
            assert power<ceiling and power<bound
            assert deadline(power,cap,index).contains(3)
            rows.append(dict(K=float(cap),n=index,p=digits(power),on_first=digits(plus),
                             on_later=digits(plus+minus),off=digits(off),unbounded=digits(bound)))
    return rows


def all_phase():
    pi = arb.pi()
    gain = -(1-arb(8)**2/200).log()/4
    result = {}
    for scale in (100,1000,10000,100000):
        delta=arb(1)/scale
        lower = gain/delta-pi/5*(1/(4*delta)).log()-2*arb(3).log()
        result['band_'+str(scale)] = digits(lower/(pi**2/2))
        if scale>=10000:
            # See accompanying estimates. No spectral or time truncation in the inequality.
            cost = 250*arb(2).log()+8*3+3*delta+(1/(8*delta)).log()+4*arb('1.3').log()
            result['full_'+str(scale)] = digits((gain/delta-cost)/(pi**2/2))
            relative = (36*delta/pi).sqrt()+delta**3
            result['relative_energy_error_'+str(scale)]=digits(2*relative+relative**2)
    small=arb(3)/100
    result['path_bound']=digits(2*((1+small)/(1-small)**3-1))
    assert 2*((1+small)/(1-small)**3-1) < arb('.27')
    return result


def flat_pulse():
    # Physical time in nanoseconds. Angular frequency in radians/ns.
    pi=arb.pi()
    tau=arb('.6')*(arb('9.2678')*arb('.1632')).sqrt()/arb('.299792458')
    low,high=pi*arb('.016'),pi*arb('.16')
    def deficit(edge):
        return pi*tau - (1/edge-(1+(high/edge).log())/high)
    edge=bracket(deficit,low,high,145)
    energy = (edge-low+edge-edge**2/high)/(high-low)
    assert 0<energy and energy<1
    return dict(tau_ns=digits(tau),cut_rad_ns=digits(edge),reflected_floor=digits(energy),
                absorption_ceiling=digits(1-energy))


def outer_control():
    # W=1/(u²+a²), a=1/(2*tau), lambda=1 matches no active band.
    # Instead use W on a finite interval for the exact multiplier check above,
    # and a two-port diagonal matched shunt with rational outer factors here.
    tau1,tau2=arb(1),arb(2)
    sigma=arb(1)/7
    def channel(tau):
        reflect=-1/(1+2*tau*sigma)
        residual=(1-reflect)/(1+reflect)-1/(tau*sigma)
        assert residual.contains(1)
        return residual
    determinant = 1/((1+4*tau1**2)*(1+4*tau2**2)).sqrt()
    return dict(admittance=[digits(channel(tau)) for tau in (tau1,tau2)],
                log_integral=digits(arb.pi()*(tau1+tau2)),det_modulus_at_one=digits(determinant),
                shifted_dc_det=digits(1/(1+4*tau1**2)))


def slot_controls():
    eps=arb(1)/10000
    rate=eps**(-2)
    alpha=arb(1)
    charge = rate/(rate+alpha)*(1-(-2*(rate+alpha)*eps).exp())
    target = [arb('0.75'),arb('0.5'),arb('0.25')]
    duration = 3*eps-sum((1-val).log()/2 for val in target)
    defect = (6*eps+(-2*(rate+alpha)*eps).exp()*sum(target)).sqrt()
    uniform = 1-(1-(-6*alpha).exp())/(6*alpha)
    assert duration<3 and defect<arb('.025')
    return dict(charge=digits(charge),total_time=digits(duration),hs_defect_bound=digits(defect),
                prescribed_unit_energy_flat_time_ceiling=digits(uniform),
                direct_rc_steady_integral=digits(arb.pi()))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    options=parser.parse_args()
    ctx.prec=256
    result=dict(optima=optima(),phase=all_phase(),flat=flat_pulse(),outer=outer_control(),
                witness=slot_controls())
    if options.test:
        print(result['optima'][17],result['phase'],result['flat'])
    elif options.out:
        options.out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        parser.error('select --test or --out FILE')


if __name__=='__main__':
    main()

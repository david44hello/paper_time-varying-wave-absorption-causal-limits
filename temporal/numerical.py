#!/usr/bin/env python3
"""Physical-time and rational-model spot checks, December 2026."""
# version 1.00 - Slab derivative, active circuit quadrature, Gaussian passive allocation and model controls.
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.linalg import expm_frechet
from models import spectrum

def profile(order, depth, matched):
    modes = np.arange(-order,order+1)
    offsets = modes[:,None]-modes
    if matched:
        # n(t)=1+b cos u where t=u+b sin u. Include dt/du.
        optical = np.arange(2048)*2*np.pi/2048
        physical = optical+depth*np.sin(optical)
        wave = 1+depth*np.cos(optical)
        samples = np.arange(-2*order,2*order+1)
        coefficients = (np.exp(-1j*samples[:,None]*physical)@wave**2)/len(optical)
        return coefficients[offsets+2*order]
    return np.eye(len(modes)) + depth/2*(abs(offsets)==1)


def result(order, width, depth, matched):
    permeability = profile(order, depth, matched)
    identity = np.eye(len(permeability))
    dielectric = permeability if matched else identity
    derivative = -width*np.block([[0*identity,permeability],[dielectric,0*identity]])
    modes = np.tile(np.arange(-order,order+1),2)
    trans,variation = expm_frechet(1j*modes[:,None]*derivative,derivative)
    count = len(permeability)
    first,second = np.split(trans[:count],2,axis=1)
    slope1,slope2 = np.split(variation[:count],2,axis=1)
    reflection = -np.linalg.solve(first-second,first+second)
    rhs = slope1+slope2+(slope1-slope2)@reflection
    slope = -np.linalg.solve(first-second,rhs)
    assert abs(reflection[order,order]+1)<1.e-12
    off = np.linalg.norm(np.delete(reflection[:,order],order))
    return slope[order,order].real/2, off



def circuit(order, rate, conductance, cap_depth, reluctance):
    """State = charge,flux. L(t)^(-1)=1+r*cos, C(t)=1+m*cos, carrier exp(st)."""
    modes = np.arange(-order, order+1)
    ident = np.eye(len(modes))
    coupling = (np.eye(len(modes), k=1)+np.eye(len(modes), k=-1))/2
    inverse_cap = np.linalg.inv(ident + cap_depth*coupling)
    shift = -1j*rate*np.diag(modes)
    system = np.block([[shift-(1+conductance)*inverse_cap, -ident-reluctance*coupling],
                       [inverse_cap, shift]])
    input_port = np.vstack([2*ident, 0*ident])
    output_port = np.hstack([inverse_cap,0*ident])
    return system, input_port, output_port


def low_and_det(model):
    system, inp, out = model
    center = inp.shape[1]//2
    state = np.linalg.solve(-system,inp)
    scattering = out@state-np.eye(inp.shape[1])
    derivative = -out@np.linalg.solve(-system,state)
    assert abs(scattering[center,center]+1)<2e-12
    return derivative[center,center].real/2, abs(np.linalg.det(scattering)), np.linalg.eigvals(system).real.max()


def integrand(freq, roots, signs):
    # Pair conjugate roots in log(|R(iw)/R(0)|), use a power series near 0.
    argument = (freq/roots)**2
    if freq < 1.e-3:
        logs = (argument*(1-argument*(.5-argument/3))).real
    else:
        logs = np.log(abs(1+argument))
    return signs@logs/(2*freq**2)


def balance(order, rate, conductance, depth):
    model = circuit(order, rate, conductance, depth, 0.)
    system, inp, out = model
    poles = np.linalg.eigvals(system)
    zeros = np.linalg.eigvals(system + inp[:,[order]]@out[[order],:])
    roots = np.r_[poles, zeros]
    signs = np.repeat([1.,-1.],len(poles))
    assert poles.real.max()<0
    knots = np.unique(np.r_[0., abs(roots.imag), np.inf])
    knots = knots[np.r_[True, np.diff(knots)>1.e-8]]
    integrals = []
    for which in (1,-1):
        def part(freq):
            return max(0.,which*integrand(freq,roots,signs))
        integrals.append(sum(quad(part,left,right,epsabs=2.e-12,epsrel=1.e-12,limit=400)[0]
                             for left,right in zip(knots[:-1],knots[1:]))/np.pi)
    theory = low_and_det(model)[0] - (1/zeros[zeros.real>0]).real.sum()
    return integrals, theory, integrals[0]-integrals[1]-theory, poles.real.max()



def gaussian_bound():
    """Passive spectral allocation at the Wang input scale, ns units."""
    tau=.004/.299792458
    weight=lambda freq:abs(spectrum(freq,False))**2
    low,high=0.,3.
    cutoff=lambda freq:freq**2*weight(freq)
    def span(value):
        return brentq(lambda freq:cutoff(freq)-value,low,1.), brentq(lambda freq:cutoff(freq)-value,1.,high)
    def mismatch(value):
        left,right=span(value)
        spent=quad(lambda freq:.5*np.log(cutoff(freq)/value)/freq**2,left,right,epsabs=2e-13)[0]
        return spent-2*np.pi**2*tau
    level=brentq(mismatch,1e-6,.9999,xtol=2e-14)
    left,right=span(level)
    reduced=quad(lambda freq:weight(freq)-level/freq**2,left,right,epsabs=2e-13)[0]
    total=quad(weight,low,high,epsabs=2e-13)[0]
    return dict(threshold_GHz_squared=level,band_GHz=[left,right],passive_absorption_ceiling=reduced/total)


def slab_sweep():
    rows=[]
    for matched in (True,False):
        for width in (.8,1.6,2.4):
            for order in (12,24,48):
                effective,off=result(order,width,.5,matched)
                if matched and order==48:
                    assert abs(effective-width-.0625*np.sin(2*width))<1e-13
                rows.append(dict(matched=matched,width=width,N=order,tau=effective,sidebands=off))
    return rows


def quadrature():
    rows=[]
    for order in (3,8,16,26):
        parts,theory,residual,abscissa=balance(order,2.,.01,.6)
        assert abs(residual)<1e-10
        rows.append(dict(order=order,loss=parts[0],gain=parts[1],theory=theory,
                         residual=residual,pole_abscissa=abscissa))
    return rows


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    data=dict(slab=slab_sweep(),waterbed=quadrature(),gaussian=gaussian_bound())
    if opts.test:
        print(data['waterbed'][-1],data['gaussian'])
    elif opts.out:
        opts.out.write_text(json.dumps(data,indent=2,sort_keys=True,allow_nan=False)+'\n')
    else:
        parser.error('provide --test or --out FILE')


if __name__=='__main__':
    main()

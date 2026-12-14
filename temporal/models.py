#!/usr/bin/env python3
"""Numerical reconstruction of idealized published wave models. December 2026."""
# version 1.20 - Check input phase sensitivity for the published magnitude-only flat spectrum.
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre


def acceleration(device):
    if device=='cpu':
        return np.asarray, np.asarray, np.linalg.solve
    import torch
    if not torch.cuda.is_available():
        raise RuntimeError('CUDA requested but unavailable')
    return lambda array: torch.as_tensor(array,device='cuda'),lambda array:array.cpu().numpy(),torch.linalg.solve


def grid(rate, edges, order):
    knots=np.unique(np.round(np.r_[0.,1.,np.mod(np.r_[edges,-edges]/rate,1.)],12))
    nodes,weights=roots_legendre(order)
    half=np.diff(knots)[:,None]*.5
    return (knots[:-1,None]+half*(1+nodes)).ravel(),(half*weights).ravel()


def square(modes):
    shift=modes[:,None]-modes
    return np.where(shift==0,0.,np.sinc(shift/2))


def spectrum(freq, ciab):
    # Frequency in GHz and time in ns. Wang t0 = 30 carrier periods.
    if ciab:
        return ((abs(freq)>.008)&(abs(freq)<.080)).astype(float)
    gaussian=lambda offset:np.exp(-.5*(2*np.pi*.85*offset)**2)
    return (gaussian(freq-1)+gaussian(freq+1))*np.exp(-2j*np.pi*30*freq)


def problem(ciab, depth, count, order):
    light=.299792458
    vacuum=376.730313668
    modes=np.arange(-count,count+1)
    identity=np.eye(len(modes))
    if ciab:
        rate=.040
        edges=np.array([.008,.080])
        refractive=np.sqrt(9.2678*.1632)
        impedance=vacuum*np.sqrt(.1632/9.2678)
        line=1.
        width=.6
        real=impedance*(.02795*identity+depth*.02765*square(modes))
        capacitive=impedance*.047*identity
    else:
        rate=.146
        edges=np.array([.5,1.5])
        refractive=np.sqrt(4.4)
        impedance=vacuum
        line=refractive
        width=.004
        real=impedance/300*identity
        shift=np.abs(modes[:,None]-modes)
        capacitive=impedance*.008*(identity+.5*depth*(shift==1))
    offsets,weights=grid(rate,edges,order)
    freq=(offsets[:,None]+modes)*rate
    omega=2*np.pi*freq
    sheet=identity+real+1j*omega[:,:,None]*capacitive
    diagonal=np.arange(len(modes))
    sheet[:,diagonal,diagonal] -= 1j*line/np.tan(omega*width*refractive/light)
    if depth==0:
        direct=1+real[0,0]+1j*omega*capacitive[0,0]-1j*line/np.tan(omega*width*refractive/light)
        assert np.allclose(sheet.diagonal(axis1=1,axis2=2),direct)
    return modes,freq,spectrum(freq,ciab),weights,sheet,real,rate,width


def phase_check(signal,phase,freq,reflected,system,weights,normalizer,device):
    """Optimize a constant spectral phase on positive frequencies with Hermitian symmetry."""
    to_device,host,solve=acceleration(device)
    positive=to_device(np.where(freq>0,signal,0.)[:,:,None]*phase)
    up=solve(to_device(system),2*positive)-positive
    down=reflected-up
    mean=weights@host(abs(up)**2+abs(down)**2).sum(axis=1)/normalizer
    cross=weights@host(up.conj()*down).sum(axis=1)/normalizer
    best=1-mean+2*abs(cross)
    return dict(best_phase_free_net=float(max(best)),mod_index=int(best.argmax()),
                positive_argument_rad=float(np.angle(-cross[best.argmax()])/2),
                quadrature_net=float(max(1-mean+2*cross.real)))


def model(ciab,depth,count,order,angles,device):
    to_device,host,solve=acceleration(device)
    modes,freq,signal,weights,system,loss,rate,width=problem(ciab,depth,count,order)
    phase=np.exp(2j*np.pi*modes[:,None]*np.arange(angles)/angles)
    exciting=to_device(signal[:,:,None]*phase)
    field=solve(to_device(system),2*exciting)
    reflected=field-exciting
    power=host(abs(reflected)**2)
    heat=host((field.conj()*(to_device(loss.astype(complex))@field)).real)
    source=abs(signal)**2
    normalizer=weights@source.sum(axis=1)
    absorbed=1-weights@power.sum(axis=1)/normalizer
    dissipated=weights@heat.sum(axis=1)/normalizer
    pump=dissipated-absorbed
    result=dict(case='Ciabattoni' if ciab else 'Wang',depth=depth,N=count,Q=order,angles=angles,
                net=[float(oper( absorbed)) for oper in (np.min,np.mean,np.max)],
                max_phase=int(absorbed.argmax()),ohmic_mean=float(dissipated.mean()),
                max_absolute_pump=float(abs(pump).max()),pump_at_best_net=float(pump[absorbed.argmax()]))
    if ciab or not depth:
        assert abs(pump).max()<2e-11
    if ciab:
        result.update(phase_check(signal,phase,freq,reflected,system,weights,normalizer,device))
    else:
        mask=(freq>.5)&(freq<1.5)
        weight=(weights[:,None]*rate*.299792458/(width*freq**2))[mask]
        ratio=power[mask]/source[mask,None]
        score=-.5*weight@np.log(ratio)
        result.update(signed_band=[float(op(score)) for op in (np.min,np.mean,np.max)],
                      band_after_power=float(-.5*weight@np.log(ratio.mean(axis=1))),
                      net_at_best_band=float(absorbed[score.argmax()]),best_band_phase=int(score.argmax()))
    assert np.isfinite(absorbed).all()
    return result


def trials(test=False):
    for ciab in (True,False):
        for depth in ([0.,1.] if ciab else [0.,.2,.4,.6]):
            settings=[(16,8,64)] if test else ([(48,24,128),(96,48,128)] if ciab else [(24,36,128),(48,72,128)])
            for count,order,angles in settings:
                yield ciab,depth,count,order,angles


def study(device,test=False):
    return [model(*task,device) for task in trials(test)]


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    data=study('cpu',opts.test)
    if opts.test:
        print(data)
    elif opts.out:
        opts.out.write_text(json.dumps(data,indent=2,sort_keys=True,allow_nan=False)+'\n')
    else:
        parser.error('provide --test or --out FILE')

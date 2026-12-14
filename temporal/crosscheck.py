#!/usr/bin/env python3
"""Time- and frequency-domain independent numeric checks. December 2026."""
# version 1.00 - Exact Courant-one delay updates, sampled pulse design, harmonic solves and projected optimization.
import argparse
import json
import os
from pathlib import Path
import traceback
import numpy as np


def spectra(torch, device, periods, samples, scale):
    """Fixed real finite Fourier grid with conjugate negative-frequency half."""
    freq=torch.fft.rfftfreq(periods*samples,d=1/samples,device=device,dtype=torch.float64)
    base=(1/(1+freq**2)).to(torch.complex128)
    signal=base.clone()
    delta=1/scale
    low=(freq>=delta)&(freq<2*delta)
    signal[low]=1j*(.01*np.pi/(2*.8*1.02))*freq[low]
    offset=abs(freq-1)
    paired=(offset>=delta)&(offset<2*delta)
    quarter=torch.floor(8*(1-delta/offset[paired]))
    signal[paired]*=torch.exp(.5j*np.pi*quarter)
    return freq,torch.stack([signal,base])


def time_domain(torch,device,periods,samples,scale,phases):
    """Unit-Courant travel in vacuum. Eliminate interior grid by shifting one round trip."""
    freq,signals=spectra(torch,device,periods,samples,scale)
    source=torch.fft.irfft(signals,dim=-1).roll(periods*samples//2,-1)
    phase=torch.arange(phases,device=device)[:,None]
    slot=torch.arange(samples,device=device)[None,:]
    conductance=.02+.01*torch.cos(2*np.pi*(phase/phases+slot/samples))
    conductance=conductance[:,None,None,:]
    drive=source.reshape(1,2,periods,samples)
    forward=torch.zeros_like(drive)
    def delayed(wave):
        flat=wave.flatten(2)
        past=flat.roll(samples//2,-1)
        past[:,:,:samples//2]=0
        return past.reshape_as(wave)
    # The delayed feedback is <=.015. Twelve traversals give a negligible residual.
    for _ in range(12):
        forward=(2*drive+conductance*delayed(forward))/(2+conductance)
    voltage=forward-delayed(forward)
    reflected=voltage-drive
    inbound=(drive**2).sum((-1,-2))
    returned=(reflected**2).sum((-1,-2))/inbound
    heat=(conductance*voltage**2).sum((-1,-2))/inbound
    retained=(forward.flatten(2)[:,:,-samples//2:]**2).sum(-1)/inbound
    error=abs(returned+heat+retained-1).max()
    transform=torch.fft.rfft(reflected[:,0].flatten(1),dim=-1)
    ratio=abs(transform[:,1:]/signals[0,1:])
    score=(-torch.log(ratio)/freq[1:]**2).sum(1)/periods/(np.pi**2/2)
    assert float(error)<1.e-10
    return dict(periods=periods,samples=samples,scale=scale,angles=phases,
                min_score=float(score.min()),max_score=float(score.max()),error=float(error),
                max_energy_change=float(abs(returned[:,0]-returned[:,1]).max()))


def projected(torch,coupling):
    """Analytic cell averages, with normalized rectangular test and trial functions."""
    size=coupling.shape[-1]
    step=3/size
    rate=1+coupling
    area=-torch.expm1(-rate*step)/rate
    cumulative=torch.cumsum(rate*step,dim=-1)
    interior=cumulative[:,:,None]-rate[:,:,None]*step-cumulative[:,None,:]
    lower=area[:,:,None]*area[:,None,:]*torch.exp(-interior)/step
    diagonal=(1-area/step)/rate
    return 2*torch.sqrt(coupling[:,None,:])*(torch.tril(lower,diagonal=-1)+torch.diag_embed(diagonal))


def optimize(torch,device,steps,starts,size):
    """Batched ascent on the third singular value of the rectangular compression."""
    torch.manual_seed(6807)
    logits=torch.randn(starts,size,device=device,requires_grad=True)
    solver=torch.optim.Adam([logits],lr=.35)
    best=-1.
    for index in range(steps):
        solver.zero_grad()
        coupling=4*torch.sigmoid(logits)
        transfer=projected(torch,coupling)
        powers=torch.linalg.svdvals(transfer)**2
        objective=powers[:,2]
        where=objective.detach().argmax()
        if float(objective[where].detach())>best:
            best=float(objective[where].detach())
            held=coupling[where].detach().cpu().tolist()
        (-objective.sum()).backward()
        solver.step()
    return dict(seed=6807,steps=steps,starts=starts,cells=size,third=best,schedule=held)


def gram(torch,device):
    """Compare harmonic compression to the trace budget in a unitary Fourier basis."""
    result=[]
    for size in (64,128,256,512):
        times=torch.arange(size,device=device)*3/size
        on=(times<.338914736952298)|((times>=.865878270668267)&(times<1.405975601618165))
        on=on|((times>=1.932939135334134)&(times<2.473036466284032))
        schedule=on.to(torch.float64)*4
        transfer=projected(torch,schedule[None,:])[0]
        power=torch.linalg.svdvals(transfer)**2
        in_modes=torch.fft.fft(transfer,dim=-1,norm='ortho')
        independent=(abs(in_modes)**2).sum(0)
        joint=-torch.log1p(-power).sum()
        diagonal=-torch.log1p(-independent).sum()
        assert diagonal<=joint+1e-10 and joint<6+1e-10
        result.append(dict(cells=size,third=float(power[2]),joint=float(joint),diagonal=float(diagonal)))
    return result


def execute(device,quick):
    import torch
    import models
    if device=='cuda' and not torch.cuda.is_available():
        raise RuntimeError('CUDA device unavailable')
    torch.set_default_dtype(torch.float64)
    result=dict(torch=str(torch.__version__),device=device)
    if device=='cuda':
        result['device_name']=torch.cuda.get_device_name(0)
    print('launch',result,flush=True)
    result['gram']=gram(torch,device)
    print('gram done',flush=True)
    result['optimum']=optimize(torch,device,*((5,2,24) if quick else (90,32,48)))
    print('optimization done',flush=True)
    runs=[(4096,16,128,4)] if quick else [(65536,16,256,16),(65536,16,512,16),
                                          (131072,16,1024,16),(131072,32,1024,16)]
    result['courant_one']=[]
    for args in runs:
        row=time_domain(torch,device,*args)
        print(row,flush=True)
        result['courant_one'].append(row)
    result['models']=models.study(device,quick)
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--device',choices=['cpu','cuda'],required=True)
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    destination=opts.out if opts.out else Path(os.environ['COLAB_OUTPUT_DIR'])
    destination.mkdir(parents=True,exist_ok=True)
    try:
        result=execute(opts.device,opts.test)
        payload=json.dumps(dict(ok=True,results=result),indent=2,allow_nan=False)
    except Exception:
        if opts.out:
            raise
        # Save the failure and permit a verified runtime release. The host checks ok explicitly.
        message=traceback.format_exc()
        print('FAILED',message,flush=True)
        payload=json.dumps(dict(ok=False,error=message))
    (destination/'validation.json').write_text(payload+'\n')


if __name__=='__main__':
    main()

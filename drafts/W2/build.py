#!/usr/bin/env python3
"""build.py Mod ... : flatten final/<Mod path>.lean and compile. Order is the caller's job."""
import sys,re,os,subprocess
D='/tmp/claude-0/s/646376591868/scratchpad/W2'
def mods():
    r=[]
    for d,_,fs in os.walk(D+'/final'):
        for f in fs:
            if f.endswith('.lean'):
                r.append(os.path.relpath(os.path.join(d,f),D+'/final')[:-5].replace('/','.'))
    return r
M=mods()
flat=lambda m:'F_'+m.replace('TauCeti.','').replace('.','_')
for a in sys.argv[1:]:
    c=[m for m in M if m==a or m.endswith('.'+a)]
    assert len(c)==1,(a,c)
    m=c[0]
    s=open(D+'/final/'+m.replace('.','/')+'.lean').read()
    for i,l in enumerate(s.split('\n')):
        if len(l)>100: print(f'LONG {m}:{i+1}: {l}')
        if l.rstrip()!=l: print(f'TRAIL {m}:{i+1}')
    def rep(x):
        return x.group(1)+(flat(x.group(2)) if x.group(2) in M else x.group(2))
    s=re.sub(r'(?m)^((?:public )?import )(\S+)',rep,s)
    open(D+'/'+flat(m)+'.lean','w').write(s)
    import time; t=time.time()
    r=subprocess.run([D+'/run.sh',flat(m)],capture_output=True,text=True)
    print(m,'%.1fs'%(time.time()-t)); print(r.stdout[:int(os.environ.get('N','6000'))])

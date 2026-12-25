import subprocess,re,os
D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/D2a-rev2'
B='TauCeti/RingTheory/'
for f in ['RingHom/VCover/PerfectField','RingHom/VCover/PerfectRefinement','Flat/Reduced/PerfectField','Filtration/BaseChange/Defs','Filtration/DeterminantLine/Adic/Algebra','WittVector/DeterminantLine/Canonical']:
    L=open(B+f+'.lean').read().split('\n')
    for i,l in enumerate(L):
        if re.match(r'(public )?import ',l):
            t=D+'/T.lean'; open(t,'w').write('\n'.join(L[:i]+L[i+1:]))
            r=subprocess.run(['/tmp/claude-0/s/646376591868/scratchpad/leanslot','lake','env','lean',t],capture_output=True,text=True)
            print(f,l,'NEEDED' if 'error' in r.stdout+r.stderr else 'removable',flush=True)

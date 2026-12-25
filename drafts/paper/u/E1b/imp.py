import subprocess
T='/home/user/TauCeti/TauCeti/'
F="RingTheory/Grassmannian/Pencil RingTheory/Length/Semilinear RingTheory/Length/BaseChange RingTheory/Filtration/Demazure/FirstStep Algebra/Module/ProjectiveLattice/DemazureChain/Cons AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/FirstStep AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/NaturalFunction".split()
for f in F:
    L=open(T+f+'.lean').read().split('\n')
    for i,l in enumerate(L):
        if l.startswith('import') or l.startswith('public import'):
            g='imp/t.lean'
            open(g,'w').write('\n'.join(L[:i]+L[i+1:]))
            r=subprocess.run(['./run.sh','/tmp/claude-0/s/646376591868/scratchpad/paper/u/E1b/'+g],capture_output=True,text=True).stdout
            if 'error' not in r: print('REMOVABLE',f,l,flush=True)
print('done')

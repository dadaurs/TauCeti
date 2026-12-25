import subprocess,sys,re
S='/tmp/claude-0/s/646376591868/scratchpad'
fs=['RingTheory/Perfect/PointModule/UniversalQuotient','RingTheory/Perfect/PointModule/PullbackExteriorPower','AlgebraicGeometry/Grassmannian/Relative/AffinePoints','AlgebraicGeometry/Frobenius/Perfection/Points','AlgebraicGeometry/Grassmannian/Perfect/Functor','AlgebraicGeometry/Grassmannian/Perfect/Projective']
def ok(t):
    open(S+'/paper/u/G2/tmpimp.lean','w').write(t)
    r=subprocess.run([S+'/leanslot','lake','env','lean',S+'/paper/u/G2/tmpimp.lean'],cwd='/home/user/TauCeti',capture_output=True,text=True)
    return r.returncode==0 and 'error' not in r.stdout
for f in fs:
    p='/home/user/TauCeti/TauCeti/'+f+'.lean'
    s=open(p).read()
    for l in re.findall(r'^(?:public )?import .*$',s,re.M):
        a=ok(s.replace(l+'\n','',1))
        b=False
        if not a and l.startswith('public'): b=ok(s.replace(l,l[7:],1))
        if a or b: print(f,l,'REMOVABLE' if a else 'PRIVATE OK',flush=True)
print('done')

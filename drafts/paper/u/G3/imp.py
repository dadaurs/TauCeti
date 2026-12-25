import subprocess,re
S='/tmp/claude-0/s/646376591868/scratchpad'; U=S+'/paper/u/G3'
def ok(t):
    open(U+'/draft/Tmpimp.lean','w').write(t)
    r=subprocess.run([U+'/build.sh','Tmpimp'],capture_output=True,text=True)
    return 'error' not in r.stdout
for f in ['Surjective','Snoc','Truncation','Projective']:
    s=open(U+'/draft/'+f+'.lean').read()
    for l in re.findall(r'^(?:public )?import .*$',s,re.M):
        a=ok(s.replace(l+'\n','',1)); b=False
        if not a and l.startswith('public'): b=ok(s.replace(l,l[7:],1))
        if a or b: print(f,l,'REMOVABLE' if a else 'PRIVATE OK',flush=True)
print('done')

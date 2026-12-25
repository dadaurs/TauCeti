import json,re,subprocess
S='/tmp/claude-0/s/646376591868/scratchpad/'
def common(f):
    s=open(S+f).read(); a=s.index('const COMMON = `'); b=s.index('`',a+16); 
    js="const SP='/tmp/claude-0/s/646376591868/scratchpad';"+s[a:b+1]+";process.stdout.write(COMMON)"
    return subprocess.run(['node','-e',js],capture_output=True,text=True,check=True).stdout
def units(f):
    s=open(S+f).read(); a=s.index('const U = {')
    if f=='desc.js': b=s.index('const go = async'); c=s.index('const T = '); d=s.index("const res = []"); body=s[c:b]+s[s.index("for (const x of ['D3','D4','D5']) U[x] +="):d]
    else: b=s.index('const go = async'); body=s[a:b]
    js="const SP='/tmp/claude-0/s/646376591868/scratchpad';const done=[],port='';"+body+";process.stdout.write(JSON.stringify(U))"
    r=subprocess.run(['node','-e',js],capture_output=True,text=True)
    if r.returncode: raise SystemExit(r.stderr[-800:])
    return json.loads(r.stdout)
base=json.load(open(S+'paper/units4.json')); byid={u['id']:u for u in base}
paper=units('paper.js'); desc=units('desc.js')
o=json.load(open('/tmp/claude-0/-home-user-TauCeti/766e4f4c-3b6f-5fdd-8010-496ef7ff5c70/tasks/wjto6y47h.output'))
r=o['result']; r=json.loads(r) if isinstance(r,str) else r
E={u['id']:u['spec'] for u in r['plan']['units']}
pri=" Theorem 8.3 has priority in this session; finish this unit from the notes and drafts that exist, without enlarging it."
mk=lambda i,sp,deps,ctx:{'id':i,'deps':deps,'spec':sp,'ctx':ctx}
W1=mk('W1',paper['W1']+'.'+pri,[],'paper'); W2=mk('W2',paper['W2'],['W1'],'paper')
e=lambda i,d:mk(i,'unit '+i+' of '+S+'coho/PLAN3.md. '+E[i]+' Units E1 to E5 and K1 to K6 are committed: use them.',d,'par')
E6=e('E6',[]);E6['spec']+=pri; E7=e('E7',['E6']);E8=e('E8',['E7'])
D=[mk('desc-'+i,desc[i]+' (Scratch folder and notes of this unit: '+S+('D3' if i=='D3' else 'qt/'+i)+'.)',d,'desc') for i,d in (('D3',[]),('D4',[]),('D5',['desc-D3']),('S1',[]))]
order=[u['id'] for u in base]; assert order[:2]==['D1a','R0']
U=[byid['D1a'],byid['R0'],W1,E6]+[u for u in base if u['id'] not in('D1a','R0')]+[W2,E7,E8]+D
ids=[u['id'] for u in U]; assert len(ids)==len(set(ids)),ids
for u in U:
    for d in u['deps']: assert d in ids
s=open(S+'t83.v1.js').read()
s=s.replace("33 parts in order of dependency, two at a time, each proved, reviewed and committed","33 parts in order of dependency, five agents at a time, each part proved, reviewed and committed; other parts of the paper only when no part of 8.3 is ready")
s=s.replace("const LANES = 2","const LANES = 6")
a=s.index("const UNITS = "); b=s.index("const U = Object")
ctx={'paper':common('paper.js'),'par':common('par.js'),'desc':common('desc.js')}
s=s[:a]+"const UNITS = "+json.dumps(U,ensure_ascii=False)+"\nconst CTX = "+json.dumps(ctx,ensure_ascii=False)+"\n"+s[b:]
i=s.index("const go = async"); j=s.index("const res = [], state")
g=s[i:j]
g=g.replace("const go = async (u) => {","const go = async (u) => {\n  const C0 = CTX[UNITS.find(x => x.id === u).ctx] || COMMON\n  const script = UNITS.find(x => x.id === u).ctx === 'desc' ? '/commit-desc ' : '/commit-unit '")
g=g.replace("run(COMMON +","run(C0 +")
assert g.count("'/commit-unit '")==2,g.count("'/commit-unit '")
assert "'feat(BS17): ...'" in g
g=g.replace("'feat(BS17): ...'","'\" + (script === '/commit-desc ' ? 'feat(<area>)' : 'feat(BS17)') + \": ...'")
k=g.rindex("'/commit-unit '"); g=g[:k]+"script"+g[k+len("'/commit-unit '"):]
g=g.replace("k < 5 &&","k < 8 &&").replace("i < 3; i++","i < 5; i++").replace("if (i === 2) break","if (i === 4) break")
s=s[:i]+g+s[j:]
open(S+'t83.js','w').write(s)
print(ids); print(g[:900]); print(re.findall(r"run '\" \+ SP \+ .{0,60}",g), [ (k,len(v)) for k,v in ctx.items()])

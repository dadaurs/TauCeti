import re,sys
for a in sys.argv[1:]:
    s=open(a+'.lean').read()
    s=s.replace("\nmodule\n","\n",1).replace("public import","import").replace("\npublic section\n","\n").replace("@[expose, ","@[").replace("@[no_expose]\n","")
    imps=re.findall(r"^import .*$",s,re.M)
    s=re.sub(r"^import .*$\n","",s,flags=re.M)
    s="\n".join(imps)+"\nimport Batteries.Tactic.Lint\nimport Mathlib.Tactic.Linter\n"+s+"\n#lint\n"
    open('Lint_'+a+'.lean','w').write(s)

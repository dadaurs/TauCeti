import re,subprocess,sys
W=sys.argv[1]
fs=["TauCeti/AlgebraicGeometry/Grassmannian/Relative/Ample.lean","TauCeti/AlgebraicGeometry/Modules/ExteriorPower/FiniteType.lean","TauCeti/Algebra/Category/ModuleCat/Sheaf/ExteriorPower/Mul/Epi.lean"]
for f in fs:
    s=open(f).read(); L=s.split('\n')
    print(f, "long:",[i+1 for i,l in enumerate(L) if len(l)>100], "trail:",[i+1 for i,l in enumerate(L) if l!=l.rstrip()])
    for i,l in enumerate(L):
        if re.match(r'(public )?import ',l):
            open(W+"/t.lean","w").write('\n'.join(L[:i]+L[i+1:]))
            r=subprocess.run([W+"/../../../leanslot","lake","env","lean",W+"/t.lean"],capture_output=True,text=True)
            print("  drop",l,"->", "FAILS (needed)" if r.returncode else "COMPILES",flush=True)

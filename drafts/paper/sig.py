import sys,re
# print docstrings + statements (up to := or where) of declarations
for f in sys.argv[1:]:
    print('=====',f)
    s=open(f).read()
    s=s[s.find('public section')if 'public section' in s else 0:]
    # split at decl
    for m in re.finditer(r'(?ms)^(@\[[^\]]*\]\s*)?(?:noncomputable |protected |private )*(theorem|lemma|def|abbrev|structure|instance|class)\b(.*?)(?=^\S)',s+'\nend\n'):
        t=m.group(0)
        if m.group(2) in('structure','class'): print(t.rstrip()); print(); continue
        i=t.find(':=\n'); j=t.find(':= '); 
        # find := at depth 0
        d=0;k=None
        for a,c in enumerate(t):
            if c in '([{⟨': d+=1
            elif c in ')]}⟩': d-=1
            elif d==0 and t.startswith(':=',a): k=a;break
            elif d==0 and t.startswith(' where',a): k=a;break
        print(t[:k].rstrip() if k else t.rstrip()); print()

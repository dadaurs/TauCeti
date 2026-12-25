import re,sys,textwrap
for p in sys.argv[1:]:
    s=open(p).read()
    def blk(m):
        t=m.group(0)
        if all(len(l)<=100 for l in t.split('\n')): return t
        out=[];para=[]
        def flush():
            if not para: return
            if any(len(l)>100 for l in para):
                first=para[0]; ind=re.match(r'\s*',first).group(0)
                sub=ind+('  ' if first.lstrip().startswith('* ') else '')
                out.extend(textwrap.wrap(' '.join(l.strip() for l in para),100,initial_indent=ind,subsequent_indent=sub,break_long_words=False,break_on_hyphens=False))
            else: out.extend(para)
            para.clear()
        for l in t.split('\n'):
            if not l.strip() or l.startswith('#') or l.startswith('/-!'): flush(); out.append(l); continue
            if l.lstrip().startswith('* '): flush()
            para.append(l)
        flush(); return '\n'.join(out)
    s=re.sub(r'/-[-!].*?-/',blk,s,flags=re.S)
    open(p,'w').write(s)

import re
s=open('/tmp/claude-0/s/646376591868/scratchpad/paper/PLAN.md').read()
u=re.findall(r"^\| ([A-Z]\d?[abc]?\d?) \|.*\| (\d+) \|$",s,re.M)
print(len(u),sum(int(x[1]) for x in u),[x[0] for x in u])
sec=s[s.index('## 5. Coverage'):s.index('**Totals.**')]
tot=0;n=0
for l in sec.split('\n'):
    if l.startswith('| ') and 'in the route' not in l and '| blocked |' not in l:
        c=l.split('|')[-2]
        m=re.findall(r"(\d+(?: \d{3})?)(?: \+ (\d+(?: \d{3})?))?, (\d+)",c)
        for a,b,k in m:
            v=int(a.replace(' ',''))+(int(b.replace(' ','')) if b else 0); tot+=v;n+=int(k)
        if not m and re.search(r"\d{3}",c): print("?",l[:60],c)
print(tot,n)

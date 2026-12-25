date -u; cd /home/user/TauCeti; python3 - <<'E'
import json,glob,os,time
n=0
for w in ('wf_40840047-5a5','wf_da293238-590','wf_1d177f93-06c'):
  d=glob.glob('/root/.claude/projects/-home-user-TauCeti/*/subagents/workflows/'+w)[0]
  L=[json.loads(l) for l in open(d+'/journal.jsonl')]; done={x.get('agentId') for x in L if x['type']=='result'}
  a={x['agentId']:(x['label'],int(time.time()-os.path.getmtime(d+'/agent-%s.jsonl'%x['agentId']))) for x in L if x['type']=='started' and x['agentId'] not in done and os.path.exists(d+'/agent-%s.jsonl'%x['agentId'])}
  a=[v for v in a.values() if v[1]<1500]; n+=len(a); print(w,a)
print(n)
E
git log --format='%h %ad %s' --date=format:%H:%M -8; echo unpushed: $(git rev-list --count origin/bs17/vdescent-sync..HEAD); df -h / | tail -1; gh api "repos/dadaurs/TauCeti/actions/runs?per_page=1" --jq .total_count

D=/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1c; cd /home/user/TauCeti; /tmp/claude-0/s/646376591868/scratchpad/leanslot lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D/o lean -Dprofiler=true -Dprofiler.threshold=800 --json --root=$D $D/$1.lean" 2>&1 | grep -v NOTE | python3 -c "
import sys,json
for l in sys.stdin:
    try: d=json.loads(l)
    except: continue
    print(d['pos'], d['data'][:350])"

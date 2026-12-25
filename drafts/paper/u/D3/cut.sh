#!/bin/bash
# cut.sh File pattern : compile File up to (excluding) first line matching pattern
cd /tmp/claude-0/s/646376591868/scratchpad/paper/u/D3
n=$(grep -n -- "$2" src/D3x/$1.lean | head -1 | cut -d: -f1)
head -$((n-1)) src/D3x/$1.lean > src/D3x/Cut$1.lean
LOPT="${LOPT:--DmaxHeartbeats=50000}" T=${T:-40} ./c.sh Cut$1 | cut -c1-${W:-700}

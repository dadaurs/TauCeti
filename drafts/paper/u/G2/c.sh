#!/bin/bash
# c.sh NAME : compile draft NAME.lean, with olean in o/
S=/tmp/claude-0/s/646376591868/scratchpad; D=$S/paper/u/G2
export PATH=$HOME/.elan/bin:$PATH; cd /home/user/TauCeti; LP=$(lake env printenv LEAN_PATH); L=$(lake env which lean)
cd $D; for f in "$@"; do $S/leanslot bash -c "cd $D; LEAN_PATH=$LP:$D/o $L --root=$D -o $D/o/$f.olean $D/$f.lean" 2>&1 | grep -v "NOTE from"; done

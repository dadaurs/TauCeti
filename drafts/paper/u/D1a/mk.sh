#!/bin/bash
# mk.sh Name : compile $U/src/D1aD/Name.lean to $U/lib/D1aD/Name.olean (module D1aD.Name)
U=/tmp/claude-0/s/646376591868/scratchpad/paper/u/D1a; cd /home/user/TauCeti
export PATH=$HOME/.elan/bin:$PATH
LP=$(lake env printenv LEAN_PATH); L=$(lake env which lean)
cd $U/src; time LEAN_PATH=$LP:$U/lib /tmp/claude-0/s/646376591868/scratchpad/leanslot $L --root=$U/src -o $U/lib/D1aD/$1.olean -i $U/lib/D1aD/$1.ilean D1aD/$1.lean 2>&1 | grep -v "NOTE from"

#!/bin/bash
# usage: c.sh Name [-o]
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/R2; cd /home/user/TauCeti
P=$($S/leanslot lake env printenv LEAN_PATH 2>/dev/null| tail -1)
O=""; [ "$2" = "-o" ] && O="-o $U/lib/R2x/$1.olean -i $U/lib/R2x/$1.ilean"
$S/leanslot lake env env LEAN_PATH=$P:$U/lib lean $PROF -R $U/src $O $U/src/R2x/$1.lean 2>&1 | grep -av "^NOTE"

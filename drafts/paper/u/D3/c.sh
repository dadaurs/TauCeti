#!/bin/bash
# usage: c.sh Name [-o]; T = seconds of Lean time, LOPT = lean options
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/D3; cd /home/user/TauCeti
[ -f $U/leanpath ] || $S/leanslot lake env printenv LEAN_PATH 2>/dev/null | tail -1 > $U/leanpath
O=""; [ "$2" = "-o" ] && O="-o $U/lib/D3x/$1.olean -i $U/lib/D3x/$1.ilean"
$S/leanslot timeout -k 5 ${T:-110} env LEAN_PATH=$(cat $U/leanpath):$U/lib lean $LOPT -R $U/src $O $U/src/D3x/$1.lean 2>&1 | grep --line-buffered -av "^NOTE"
echo "exit ${PIPESTATUS[0]}"

#!/bin/bash
# usage: c.sh Name [-o] : compile src/P8a/Name.lean; with -o write its olean to lib/P8a
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/P8a; export PATH=$HOME/.elan/bin:$PATH; cd /home/user/TauCeti
P=$(lake env printenv LEAN_PATH | tail -1)
O=""; [ "$2" = "-o" ] && O="-o $U/lib/P8a/$1.olean -i $U/lib/P8a/$1.ilean"
$S/leanslot lake env env LEAN_PATH=$P:$U/lib lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.unusedVariables.analyzeTactics=true -R $U/src $O $U/src/P8a/$1.lean 2>&1 | grep -av "^NOTE"

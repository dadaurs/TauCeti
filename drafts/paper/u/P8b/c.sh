#!/bin/bash
# usage: c.sh Name [-o] : compile src/P8b/Name.lean; with -o write its olean to lib/P8b
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/P8b; export PATH=$HOME/.elan/bin:$PATH; cd /home/user/TauCeti
[ -f $U/path ] || lake env printenv LEAN_PATH | tail -1 > $U/path
O=""; [ "$2" = "-o" ] && O="-o $U/lib/P8b/$1.olean -i $U/lib/P8b/$1.ilean"
$S/leanslot lake env env LEAN_PATH=$(cat $U/path):$U/lib lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.unusedVariables.analyzeTactics=true -R $U/src $O $U/src/P8b/$1.lean 2>&1 | grep -av "^NOTE"

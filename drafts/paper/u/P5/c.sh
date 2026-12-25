#!/bin/bash
# usage: c.sh Name [-o]   (compiles src/P5x/Name.lean; -o writes the olean, for import P5x.Name)
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/P5; cd /home/user/TauCeti
[ -s $U/path ] || $S/leanslot lake env printenv LEAN_PATH 2>/dev/null| tail -1 > $U/path
O=""; [ "$2" = "-o" ] && O="-o $U/lib/P5x/$1.olean -i $U/lib/P5x/$1.ilean"
$S/leanslot lake env env LEAN_PATH=$(cat $U/path):$U/lib lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -R $U/src $O $U/src/P5x/$1.lean 2>&1 | grep -av "^NOTE"

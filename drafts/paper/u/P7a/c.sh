#!/bin/bash
# usage: c.sh Name [-o]   (compiles src/P7a/Name.lean; -o writes the olean, for import P7a.Name)
S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/P7a; cd /home/user/TauCeti
O=""; [ "$2" = "-o" ] && O="-o $U/lib/P7a/$1.olean -i $U/lib/P7a/$1.ilean"
$S/leanslot lake env env LEAN_PATH=$(cat $U/path):$U/lib lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -R $U/src $O $U/src/P7a/$1.lean 2>&1 | grep -av "^NOTE"

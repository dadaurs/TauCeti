#!/bin/bash
cd /home/user/TauCeti
time /tmp/claude-0/s/646376591868/scratchpad/leanslot lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.unusedVariables.analyzeTactics=true "$@" 2>&1 | grep -v NOTE

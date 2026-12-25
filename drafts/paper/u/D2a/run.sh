cd /home/user/TauCeti
/tmp/claude-0/s/646376591868/scratchpad/leanslot lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$1" 2>&1 | grep -v "NOTE from" | grep -v "^inst"

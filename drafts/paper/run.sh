#!/bin/bash
cd /home/user/TauCeti; S=/tmp/claude-0/s/646376591868/scratchpad
time $S/leanslot lake env lean ${1:-$S/paper/Stmts83.lean} 2>&1 | grep -v "NOTE\|declaration uses .sorry" 

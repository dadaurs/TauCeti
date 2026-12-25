#!/bin/bash
# hb.sh Draft Module.Path : copy draft into the tree and build it
S=/tmp/claude-0/s/646376591868/scratchpad; cd /home/user/TauCeti
cp $S/paper/u/N1b/$1.lean $2.lean; $S/leanslot lake build ${2//\//.} 2>&1 | grep -v NOTE | tail -40

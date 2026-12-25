#!/bin/bash
S=/tmp/claude-0/s/646376591868/scratchpad; cd /home/user/TauCeti
$S/leanslot lake env lean $S/paper/u/N1a/$1.lean 2>&1 | grep -v NOTE

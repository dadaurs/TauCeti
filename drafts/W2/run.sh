#!/bin/bash
# usage: run.sh File  (compiles scratch W2/File.lean to olean; import as File)
D=/tmp/claude-0/s/646376591868/scratchpad/W2
cd /home/user/TauCeti
export TIMEFORMAT="lean time real %R user %U"
/tmp/claude-0/s/646376591868/scratchpad/leanslot lake env bash -c "time LEAN_PATH=\$LEAN_PATH:$D lean -Dprofiler=true -Dprofiler.threshold=2500 -R $D -o $D/$1.olean $D/$1.lean" 2>&1 | grep -v "^NOTE from\|^	\|^cumulative"

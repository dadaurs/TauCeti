#!/bin/bash
# usage: run.sh File  (compiles scratch File.lean to olean)
D=/tmp/claude-0/s/646376591868/scratchpad/coho
T=$(cat /home/user/TauCeti/lean-toolchain)
cd $D
export LEAN_PATH=$(cat $D/leanpath):$D
/tmp/claude-0/s/646376591868/scratchpad/leanslot lean +$T -R $D -o $D/$1.olean $D/$1.lean

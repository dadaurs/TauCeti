#!/bin/bash
cd /home/user/TauCeti; S=/tmp/claude-0/s/646376591868/scratchpad; D=$S/paper/u/N1c
f=$(basename $1 .lean)
$S/leanslot lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D/o lean -o $D/o/$f.olean -i $D/o/$f.ilean --root=$D $D/$f.lean" 2>&1 | grep -v "NOTE"

#!/bin/bash
# copy a finished draft to the tree and build
S=/tmp/claude-0/s/646376591868/scratchpad; cd /home/user/TauCeti
B=TauCeti/AlgebraicGeometry/Frobenius/Perfect; case $1 in Points) M=$B/Points;; *) M=$B/PointModule/$1;; esac
cp $S/paper/u/N1a/$1.lean $M.lean; $S/leanslot lake build ${M//\//.} 2>&1 | grep -v NOTE | tail

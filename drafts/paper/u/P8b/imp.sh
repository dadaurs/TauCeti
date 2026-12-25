#!/bin/bash
# try to remove each import of src/P8b/$1.lean; prints the removable ones
U=/tmp/claude-0/s/646376591868/scratchpad/paper/u/P8b; cd $U
grep -n "^\(public \)\?import" src/P8b/$1.lean | while IFS=: read n l; do
  sed "${n}d" src/P8b/$1.lean > src/P8b/Tmp$1.lean
  r=$(./c.sh Tmp$1 | grep -a "error" | head -1); [ -z "$r" ] && echo "$1: removable: $l"
done; rm -f src/P8b/Tmp$1.lean

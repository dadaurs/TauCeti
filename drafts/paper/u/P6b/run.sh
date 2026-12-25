/tmp/claude-0/s/646376591868/scratchpad/leanslot lake env lean $1 2>&1| grep -v NOTE;  python3 -c "
for i,l in enumerate(open('$1')):
  if len(l)>101: print(i+1,l)"

import re
s=open('/tmp/claude-0/s/646376591868/scratchpad/W2/PJ.lean').read()
i=s.index("/-- strong trans -/")
open('/tmp/claude-0/s/646376591868/scratchpad/W2/PJa.lean','w').write(s[:i].replace("private theorem","theorem")+"\nend TauCeti\n")

#!/bin/bash
cd /home/user/TauCeti
timeout 595 /tmp/claude-0/s/646376591868/scratchpad/leanslot lake build "$@" 2>&1 | grep -v "^NOTE\|^trace\|✔" | cut -c1-1500 | tail -80

#!/bin/bash
cd /home/user/TauCeti; /tmp/claude-0/s/646376591868/scratchpad/leanslot lake env lean "$@" 2>&1 | grep -v "^NOTE from"

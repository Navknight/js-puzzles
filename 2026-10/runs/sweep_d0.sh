#!/bin/bash
# sweep giant size for hyp_d0.txt, 3 single-threaded runs at a time
cd "$(dirname "$0")/.."
seq 20 60 | xargs -P 3 -I{} sh -c 'sed "s/SIZE/{}/" hyp_d0.txt | timeout 900 ./capitols 1 16 > runs/d0_{}.log 2>&1; echo "size {}: $(grep -E "done|answer|pruned" runs/d0_{}.log | tail -n 1) (exit $?)"'

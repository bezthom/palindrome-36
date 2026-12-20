#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Search.lean Proof.lean Complete.lean Run.lean Cap.lean generate.py examples.sh independent.cpp table.csv lean-toolchain "$work/"
cd "$work"
export LEAN_PATH=.
lean --version
lean -DwarningAsError=true -o Search.olean -c Search.c Search.lean
lean -DwarningAsError=true -o Proof.olean Proof.lean
sh examples.sh
g++ -std=c++17 -O3 -march=native independent.cpp -o independent
./independent > reproduced.csv
diff -u table.csv reproduced.csv
echo "Independent enumeration matched."
lean -DwarningAsError=true Complete.lean
lean -c Run.c Run.lean
leanc -O3 Search.c Run.c -o scan
./scan

#!/bin/sh
set -eu
lean -o Cap.olean Cap.lean
python3 generate.py four 0101010101012121212121232323232323 11 > Four.lean
python3 generate.py five 01010101212121232323234343434 7 > Five.lean
lean Four.lean
lean Five.lean

#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
python3 certificate.py > "$tmp/Witness.lean"
cmp Witness.lean "$tmp/Witness.lean"
lean -c "$tmp/main.c" -o "$tmp/Main.olean" Main.lean
for module in Cap Witness Result; do
    lean -o "$tmp/$module.olean" "$module.lean"
done
leanc -O3 -o "$tmp/scan" "$tmp/main.c"
"$tmp/scan"
for name in search audit; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" > "$tmp/$name.csv"
    cmp table.csv "$tmp/$name.csv"
    echo "$name matched table.csv"
done
if [ "${1:-}" = "--native" ]; then
    lean -o "$tmp/Native.olean" Native.lean
    lean Complete.lean
fi

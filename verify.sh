#!/bin/bash
set -eu
cd "$(dirname "$0")"
BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin}"
[[ "$BIN" = /* ]]
export PATH="$BIN:$PATH"
"$BIN/lean" --version | grep 'version 4.36.0,'
"$BIN/lake" build WS2Full
export LEAN_PATH="$PWD/.lake/build/lib/lean"
"$BIN/lean" WS2Full/AuditPaper.lean > audit.txt
cat audit.txt
test "$(grep -Ec 'depends on axioms: \[propext, Classical\.choice(\.\{u\})?, Quot\.sound(\.\{u\})?\]' audit.txt)" = 12
grep -F 'WS2Full.Paper.ws2_paper : PaperResults' audit.txt
echo 'WS2Full checks passed'

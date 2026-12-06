#!/usr/bin/env bash
# Run every script under scripts/numerics and scripts/explore and record the outcome.
#
#   scripts/run_all.sh [-j JOBS] [-t SECONDS] [NAME ...]
#   PYTHON=/path/to/python scripts/run_all.sh        (default: python3)
#
# The scripts need Python 3 with the packages in scripts/requirements.txt (numpy, mpmath 1.4 or
# later). Each script is run from its own folder.
#
# A script is "asserting" when its source contains an `assert` statement or it exits through
# `sys.exit`/`raise` on a failed check; it passes when it exits with status 0. Scripts that need
# arguments take them from scripts/numerics/ARGS.tsv (name <tab> arguments). The table is written to
# scripts/RUN-RESULTS.tsv (name, asserting, status, seconds) and is read by scripts/inventory.py
# and scripts/README.md. The exit status is 0 when every asserting script passes.
set -uo pipefail
cd "$(dirname "$0")/.."
jobs=4; limit=3600
while getopts "j:t:" o; do
  case $o in j) jobs=$OPTARG;; t) limit=$OPTARG;; *) exit 2;; esac
done
shift $((OPTIND - 1))
out=scripts/RUN-RESULTS.tsv
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

run_one() {
  f=$1; limit=$2; tmp=$3
  name=${f#scripts/}
  args=""
  if [ -f scripts/numerics/ARGS.tsv ]; then
    args=$(awk -F'\t' -v n="$(basename "$f")" '$1 == n {print $2}' scripts/numerics/ARGS.tsv)
  fi
  if grep -qE '^\s*assert\b|sys\.exit\(|raise (SystemExit|AssertionError)' "$f"; then a=yes; else a=no; fi
  start=$(date +%s.%N)
  # shellcheck disable=SC2086
  (cd "$(dirname "$f")" && timeout "$limit" "${PYTHON:-python3}" "$(basename "$f")" $args) \
    > "$tmp/$(basename "$f").log" 2>&1
  rc=$?
  end=$(date +%s.%N)
  secs=$(awk -v s="$start" -v e="$end" 'BEGIN {printf "%.1f", e - s}')
  case $rc in 0) st=pass;; 124) st=timeout;; *) st="fail($rc)";; esac
  printf '%s\t%s\t%s\t%s\n' "$name" "$a" "$st" "$secs" > "$tmp/$(basename "$f").row"
  if [ "$st" != pass ]; then tail -5 "$tmp/$(basename "$f").log" | sed "s|^|    $name: |" >&2; fi
}
export -f run_one

if [ $# -gt 0 ]; then
  files=()
  for n in "$@"; do files+=("$(ls scripts/numerics/"$n" scripts/explore/"$n" 2>/dev/null | head -1)"); done
else
  mapfile -t files < <(ls scripts/numerics/*.py scripts/explore/*.py)
fi
printf '%s\n' "${files[@]}" | xargs -P "$jobs" -I{} bash -c 'run_one "$1" "$2" "$3"' _ {} "$limit" "$tmp"

if [ $# -gt 0 ] && [ -f "$out" ]; then
  # partial run: replace the rows of the named scripts, keep the others
  for r in "$tmp"/*.row; do
    n=$(cut -f1 "$r")
    grep -v -P "^\Q$n\E\t" "$out" > "$tmp/keep" || true
    cat "$tmp/keep" "$r" > "$out.new"; mv "$out.new" "$out"
  done
  { head -1 "$out"; tail -n +2 "$out" | sort; } > "$out.new"; mv "$out.new" "$out"
else
  { printf 'script\tasserting\tstatus\tseconds\n'; cat "$tmp"/*.row | sort; } > "$out"
fi
total=$(($(wc -l < "$out") - 1))
passed=$(awk -F'\t' 'NR > 1 && $3 == "pass"' "$out" | wc -l)
bad=$(awk -F'\t' 'NR > 1 && $2 == "yes" && $3 != "pass"' "$out" | wc -l)
echo "$passed of $total scripts pass; asserting scripts not passing: $bad"
awk -F'\t' 'NR > 1 && $3 != "pass" {print "  " $1 "  " $3}' "$out"
[ "$bad" -eq 0 ]

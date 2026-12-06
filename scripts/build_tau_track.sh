#!/usr/bin/env bash
# Build tau-track under a memory limit, then check the root file.
#
#   scripts/build_tau_track.sh [DIR]        DIR defaults to tau-track
#   MEM=24G ROOTMEM=24G scripts/build_tau_track.sh
#
# Some modules need 8 to 10 GB while they are elaborated (LatticeLadder/EightSquares,
# HalfPlaneLifts, RungForms; HodgeOnPowers/CodimTwoFour), and Lake starts as many jobs as the
# machine has cores. When a build is stopped by the memory limit (exit status 137, or 143 when systemd stops the scope after an OOM kill), it is run
# again with fewer jobs at a time (LEAN_NUM_THREADS = 4, 2, 1); what is already built is kept.
#
# The root file TauTrack.lean imports every module except the Challenge files. It is not part of
# the default build (elaborating it loads the whole library at once, about 16 GB); it is checked
# at the end with `lake env lean TauTrack.lean` under ROOTMEM, which succeeds exactly when all the
# modules can be imported together.
#
# Without `allowNonModules = true` in the lakefile, Lake replays the "module system" warnings of every
# imported module and, on large import closures, runs out of memory or aborts with "Stack overflow
# detected". As a precaution Lake and Lean are also run with LEAN_MAIN_USE_THREAD=1 and
# LEAN_STACK_SIZE_KB=2097152 (a main thread with a 2 GB stack).
#
# Output is filtered of the "module system" notices. Exit status: 0 when both steps pass.
set -uo pipefail
dir=${1:-"$(dirname "$0")/../tau-track"}
mem=${MEM:-24G}
rootmem=${ROOTMEM:-24G}
cd "$dir" || exit 2
export LEAN_MAIN_USE_THREAD=${LEAN_MAIN_USE_THREAD:-1} LEAN_STACK_SIZE_KB=${LEAN_STACK_SIZE_KB:-2097152}
run() {  # run THREADS MEMORY [targets]
  local threads=$1 m=$2; shift 2
  if [ "$threads" = all ]; then
    systemd-run --user --scope -q -p MemoryMax="$m" -p MemorySwapMax=0 lake build "$@" 2>&1
  else
    systemd-run --user --scope -q -p MemoryMax="$m" -p MemorySwapMax=0 \
      env LEAN_NUM_THREADS="$threads" lake build "$@" 2>&1
  fi | grep -v "module system" | grep -vE "Replayed|:irArts|^⚠ .* Built|^✔ |^ℹ " | tail -60
  return "${PIPESTATUS[0]}"
}
rc=1
for threads in all 4 2 1; do
  echo "== lake build (jobs: $threads, memory limit $mem)"
  run "$threads" "$mem"; rc=$?
  [ "$rc" -eq 137 ] || [ "$rc" -eq 143 ] || break    # 143: the scope was stopped after an OOM kill
  echo "   stopped by the memory limit; trying again with fewer jobs"
done
[ "$rc" -eq 0 ] || { echo "build failed (exit $rc)"; exit "$rc"; }
echo "== root file (memory limit $rootmem)"
systemd-run --user --scope -q -p MemoryMax="$rootmem" -p MemorySwapMax=0 lake env lean TauTrack.lean 2>&1 \
  | grep -v "module system" | tail -20
rc=${PIPESTATUS[0]}
[ "$rc" -eq 0 ] && echo "root file checks: every module imports together" || echo "root file failed (exit $rc)"
exit "$rc"

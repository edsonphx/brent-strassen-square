#!/usr/bin/env bash
# Build ordered waves of independent LWH kernel certificates in one Lake workspace.
set -euo pipefail

workers=${1:-1}
first=${2:-0}
last=${3:-24}
if (( $# > 3 )) || [[ ! $workers =~ ^[1-8]$ || ! $first =~ ^[0-9]{1,2}$ || ! $last =~ ^[0-9]{1,2}$ ]]; then
    echo "Usage: $0 [workers: 1–8] [first block: 0–24] [last block: 0–24]" >&2
    exit 2
fi
first=$((10#$first))
last=$((10#$last))
if (( first > last || last > 24 )); then
    echo "Expected 0 <= first <= last <= 24" >&2
    exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
LEAN_NUM_THREADS=1 lake --rehash build +Brent.LWH.Kernel +Mathlib.Tactic.FinCases
for (( start=first; start<=last; start+=workers )); do
    targets=()
    for (( block=start; block<=last && block<start+workers; block++ )); do
        printf -v target '+Brent.Generated.LWHKernelBlocks.K%02d' "$block"
        targets+=("$target")
    done
    printf 'Building %s through %s\n' "${targets[0]#+}" "${targets[-1]#+}"
    SECONDS=0
    LEAN_NUM_THREADS=$workers lake --rehash build "${targets[@]}"
    printf 'Group wall time: %s s\n' "$SECONDS"
done

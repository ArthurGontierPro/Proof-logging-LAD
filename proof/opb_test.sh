#!/usr/bin/env bash
# Checks that the model written by LAD -O is identical to the output of
# cake_pb_iso, on every (pattern, target) pair of tests/manifest.txt.
set -u

HERE=$(dirname "$0")
LAD=${LAD:-$HERE/../main}
. "$HERE/toolpaths.sh"
WORK=$(mktemp -d); trap 'rm -rf "$WORK"' EXIT

pairs=$(grep -v '^[[:space:]]*#' "$HERE/tests/manifest.txt" | awk 'NF{print $1, $2}' | sort -u)

ok=0; bad=0
while read -r pat tgt; do
    [ -n "$pat" ] || continue
    p="$HERE/tests/$pat.lad"; t="$HERE/tests/$tgt.lad"
    "$LAD" -p "$p" -t "$t" -f 0 -c 0 -O "$WORK/ours.opb" >/dev/null 2>&1
    "$ISO" "$p" "$t" > "$WORK/cake.opb" 2>/dev/null
    if [ ! -s "$WORK/cake.opb" ]; then
        echo "SKIP  $pat -> $tgt  (cake_pb_iso could not read it)"
        continue
    fi
    if diff -q "$WORK/ours.opb" "$WORK/cake.opb" >/dev/null; then
        echo "ok    $pat -> $tgt  ($(wc -l < "$WORK/cake.opb") constraints)"
        ok=$((ok+1))
    else
        echo "DIFF  $pat -> $tgt"
        diff "$WORK/ours.opb" "$WORK/cake.opb" | head -6
        bad=$((bad+1))
    fi
done <<< "$pairs"

echo
echo "$ok identical, $bad differing"
[ "$bad" -eq 0 ]

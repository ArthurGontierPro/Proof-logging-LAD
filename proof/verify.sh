#!/usr/bin/env bash
# End-to-end proof check for an LAD instance.
#   verify.sh <pattern.lad> <target.lad> [extra LAD args...]
# Runs LAD with -P, checks the proof with veripb against the model of cake_pb_iso,
# then translates it with veripb --elaborate and checks the result with cake_pb_iso.
# cake_pb_iso is stricter than LAD on the input format: no blank line at the end,
# and exactly as many successors as declared.
set -u

PAT=$1; TGT=$2; shift 2
LAD=${LAD:-$(dirname "$0")/../main}
. "$(dirname "$0")/toolpaths.sh"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

"$LAD" -p "$PAT" -t "$TGT" -P "$WORK/out.pbp" "$@" >/dev/null || { echo "LAD failed"; exit 1; }
"$ISO" "$PAT" "$TGT" > "$WORK/enc.opb" 2>/dev/null || { echo "cake_pb_iso could not read the instance"; exit 1; }

asserts=$(grep -cE '^(@[^ ]+ )?a ' "$WORK/out.pbp")
echo "proof: $(grep -E '^(@[^ ]+ )?(pol|sol|rup|a) ' "$WORK/out.pbp" | head -1)   (${asserts} unchecked assertions)"
echo -n "veripb:      "; "$VPB" "$WORK/enc.opb" "$WORK/out.pbp" 2>&1 | grep '^s ' || echo "FAILED"

if "$VPB" "$WORK/enc.opb" "$WORK/out.pbp" --elaborate "$WORK/k.pbp" --ignore-file-path-check >/dev/null 2>&1; then
  echo -n "cake_pb_iso: "; "$ISO" "$PAT" "$TGT" "$WORK/k.pbp" 2>&1 | grep '^s ' || echo "FAILED"
else
  echo "cake_pb_iso: not run (veripb --elaborate failed)"
fi

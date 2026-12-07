#!/usr/bin/env bash
# Regression check for LAD's VeriPB proof logging.
#
# Runs every case in tests/manifest.txt through
#   LAD -P  ->  veripb  ->  veripb --elaborate  ->  cake_pb_iso
# and checks that each one is verified with the expected answer, with no unchecked
# assertion.  Exits non-zero if any case fails.
#
#   make prove-test            # from the repo root
#   proof/prove_test.sh        # directly
# Set LAD, VPB and ISO to choose the programs (see toolpaths.sh).
set -u

DIR=$(cd "$(dirname "$0")" && pwd)
LAD=${LAD:-$DIR/../main}
. "$DIR/toolpaths.sh"
MAN=$DIR/tests/manifest.txt

for t in "$LAD" "$VPB" "$ISO"; do
    [ -x "$t" ] || { echo "prove-test: required tool not executable: $t"; \
                     echo "  (set LAD / VPB / ISO env vars to override)"; exit 2; }
done
[ -f "$MAN" ] || { echo "prove-test: missing manifest $MAN"; exit 2; }

pass=0 fail=0
while IFS= read -r line || [ -n "$line" ]; do
    line=${line%%#*}                       # strip inline comments
    read -r pat tgt expect args <<<"$line"
    [ -z "${pat:-}" ] && continue
    P=$DIR/tests/$pat.lad T=$DIR/tests/$tgt.lad
    label="$pat -> $tgt [$args]"
    case "$expect" in
        ISO)    want="s VERIFIED SUBGRAPH ISOMORPHIC" ;;
        NOTISO) want="s VERIFIED NOT SUBGRAPH ISOMORPHIC" ;;
        *) echo "FAIL  $label : bad expected verdict '$expect' in manifest"; fail=$((fail+1)); continue ;;
    esac

    W=$(mktemp -d)
    if ! "$LAD" -p "$P" -t "$T" -P "$W/o.pbp" $args >/dev/null 2>&1 || [ ! -s "$W/o.pbp" ]; then
        echo "FAIL  $label : LAD produced no proof"; fail=$((fail+1)); rm -rf "$W"; continue
    fi
    "$ISO" "$P" "$T" > "$W/e.opb" 2>/dev/null

    a=$(grep -cE '^(@[^ ]+ )?a ' "$W/o.pbp")
    dev=$("$VPB" "$W/e.opb" "$W/o.pbp" 2>&1 | grep -m1 '^s ')
    cake=""
    if "$VPB" "$W/e.opb" "$W/o.pbp" --elaborate "$W/k.pbp" --ignore-file-path-check >/dev/null 2>&1; then
        cake=$("$ISO" "$P" "$T" "$W/k.pbp" 2>&1 | grep -m1 '^s ')
    fi
    rm -rf "$W"

    if [ "$a" -ne 0 ]; then
        echo "FAIL  $label : $a unchecked assertion(s)"; fail=$((fail+1))
    elif ! printf '%s\n' "$dev" | grep -q '^s VERIFIED'; then
        echo "FAIL  $label : veripb = '${dev:-no s-line}'"; fail=$((fail+1))
    elif [ "$cake" != "$want" ]; then
        echo "FAIL  $label : cake_pb_iso = '${cake:-n/a}' (wanted '$want')"; fail=$((fail+1))
    else
        echo "ok    $label : $cake"; pass=$((pass+1))
    fi
done < "$MAN"

echo "----------------------------------------------------------------"
echo "prove-test: $pass passed, $fail failed"
[ "$fail" -eq 0 ]

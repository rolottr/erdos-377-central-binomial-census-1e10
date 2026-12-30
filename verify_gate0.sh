#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/gate0"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

controls() {
    local status=0
    python3 "$1" --self-test | tee "$tmp/control"
    grep -qx CONTROL_OK "$tmp/control"
    python3 "$1" "$2" > "$tmp/plant" || status=$?
    [[ $status == 10 ]]
    grep -q '^VIOLATION:' "$tmp/plant"
}

controls local/verify.py --plant
controls compute/verify_377_compute.py --plant-violation
cp local/verify.py "$tmp/"
python3 "$tmp/verify.py" --constants
diff -u local/constants.json "$tmp/constants.json"
python3 compute/verify_377_compute.py --write-constants "$tmp/compute.json"
diff -u compute/constants.json "$tmp/compute.json"
echo "Gate-0 checks, controls and constants passed."

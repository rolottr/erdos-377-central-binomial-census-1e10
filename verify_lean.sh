#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean/erdos377"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|skipKernelTC)\b' Erdos377.lean; then
    exit 1
fi
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake build
lake env leanchecker Erdos377

audit=$(mktemp -d)
trap 'rm -rf "$audit"' EXIT
names=(
    missing_iff count_le_boxes count_le log_budget power_tail sum_mass
    local_mass mem_survivors mass_eq f_eq weight_mono full_interval
    persists unbounded_iff_common_blocks bounded_of_syndetic
    count_le_initial mass_le_initial prefix_transfer
)
diff -u <(printf '%s\n' "${names[@]}") <(awk '/^theorem / { print $2 }' Erdos377.lean)
{
    echo "import Erdos377"
    printf '#print axioms Erdos377.%s\n' "${names[@]}"
} > "$audit/Audit.lean"
lake env lean "$audit/Audit.lean" | tee "$audit/output"
printf "'Erdos377.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "${names[@]}" > "$audit/expected"
diff -u "$audit/expected" "$audit/output"
echo "Verified ${#names[@]} public theorems."

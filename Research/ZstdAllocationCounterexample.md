# A 17-byte witness against unguarded default reuse

[ImplicitCounterexample](../RCompress/Formats/Zstd/Catalogue/Allocation/ImplicitCounterexample.lean) fixes two literal bytes A and B and emits a length-three copy using the first repeat offset. The ordinary first offset is one. The second context uses a formatted dictionary with initial repeats two, four and eight. Both executions stay within already emitted data for the copy, yet they select different origins. Checking only whether commands read dictionary content would miss this case.

[NJZeroStudy](../Experiments/NJZeroStudy.lean) records the actual header, payload, formatted file and both complete outputs in [NJZero](Data/NJZero.csv). The example uses the existing zero-default convention. Recreate it with `lake exe AllocationFileStudy NJZero | cmp - Research/Data/NJZero.csv`. The optional external check below uses an independent decoder on the exact bytes.

```bash
set -euo pipefail
mkdir -p .research-cache
dir=$(mktemp -d .research-cache/default-cross.XXXXXXXX)
zstd --version
{
  read -r header
  IFS=, read -r wire dictionary first second n m
  printf '%s' "$wire" | xxd -r -p > "$dir/frame.zst"
  printf '%s' "$dictionary" | xxd -r -p > "$dir/source.dict"
  printf '%s' "$first" | xxd -r -p > "$dir/original"
  printf '%s' "$second" | xxd -r -p > "$dir/modified"
  zstd -qdc < "$dir/frame.zst" | cmp - "$dir/original"
  zstd -qdc -D "$dir/source.dict" < "$dir/frame.zst" | cmp - "$dir/modified"
} < Research/Data/NJZero.csv
printf 'both counterexample outputs matched\n'
```

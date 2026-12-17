# Pair rewritten frames with their actual receiver files

[RewriteVectors](../RCompress/Formats/Zstd/Catalogue/Relabel/RewriteVectors.lean) uses the validated packet drivers on both sides. [NITrailStudy](../Experiments/NITrailStudy.lean) emits paired dictionary files and complete compressed frames in [NITrail](Data/NITrail.csv). Original IDs exercise the one-, two- and four-byte cases. Rewritten frames cover omission, wider and narrower IDs, and unchanged labels. A receiver using a default still gets the original nonzero formatted file. No registration or public distribution is claimed.

Recreate the CSV with `lake exe RelabelSeriesStudy NITrail | cmp - Research/Data/NITrail.csv`. Run the optional independent decoder check from the project root. Each frame uses its paired dictionary and the entire expected output.

```bash
set -euo pipefail
mkdir -p .research-cache
dir=$(mktemp -d .research-cache/remap-cross.XXXXXXXX)
zstd --version
n=0
{
  read -r header
  while IFS=, read -r src dst length before after left right old new out
  do
    printf '%s' "$out" | xxd -r -p > "$dir/expected"
    printf '%s' "$left" | xxd -r -p > "$dir/a.dict"
    printf '%s' "$right" | xxd -r -p > "$dir/b.dict"
    printf '%s' "$old" | xxd -r -p | zstd -qdc -D "$dir/a.dict" | cmp - "$dir/expected"
    printf '%s' "$new" | xxd -r -p | zstd -qdc -D "$dir/b.dict" | cmp - "$dir/expected"
    n=$((n+1))
  done
} < Research/Data/NITrail.csv
test "$n" -eq 84
printf 'matched %s paired dictionary frames\n' "$n"
```

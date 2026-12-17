# Cross-check named frames and compose independently loaded dictionaries

[MixedDictionaries](../RCompress/Formats/Zstd/Catalogue/MixedDictionaries.lean) composes arbitrary accepted files through the stream concatenation theorem. [NHControlStudy](../Experiments/NHControlStudy.lean) uses a named first source selected from twelve boundary IDs, four distances and four match lengths, followed by a second dictionary with a different ID. It checks the two-frame result and an insufficient cumulative grant. [NHControl](Data/NHControl.csv) includes the first file, its dictionary and expected bytes in hexadecimal. The independent check below validates each first frame under its own dictionary. The multi-dictionary switch itself is exercised by Lean.

Reproduce the CSV with `lake exe CatalogueStreamStudy NHControl | cmp - Research/Data/NHControl.csv`. The optional external check requires a writable scratch directory and uses the Zstandard CLI only as a vector decoder.

```bash
set -euo pipefail
mkdir -p .research-cache
dir=$(mktemp -d .research-cache/catalogue-cross.XXXXXXXX)
zstd --version
n=0
{
  read -r header
  while IFS=, read -r id distance length dict wire out pair pairLength
  do
    printf '%s' "$dict" | xxd -r -p > "$dir/source.dict"
    printf '%s' "$out" | xxd -r -p > "$dir/expected"
    printf '%s' "$wire" | xxd -r -p | zstd -qdc -D "$dir/source.dict" | cmp - "$dir/expected"
    n=$((n+1))
  done
} < Research/Data/NHControl.csv
test "$n" -eq 192
printf 'matched %s complete dictionary frames\n' "$n"
```

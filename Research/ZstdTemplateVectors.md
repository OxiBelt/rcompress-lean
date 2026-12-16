# Interoperability vectors for paired literal frames

[TemplateVectors](../RCompress/Formats/Zstd/Templates/TemplateVectors.lean) forces four streams even when the normal policy would emit one. This isolates lengths 6 and 9, the literal size boundaries and the marker in an empty fourth lane. The endpoint suite also contains a fresh and inherited pair for every one of the 241 origins, both tie witnesses and frames from the identity and greedy sources.

[KPWireStudy](../KPWireStudy.lean) writes matching .bin and .zst files and the manifest [KPWire](Data/KPWire.csv). It checks both window policies and the exact output budget. The external decoder is a vector cross-check only. The kernel proof does not rely on its behavior.

Run after `lake build` from the project root.

```bash
set -eo pipefail
.lake/build/bin/KPWireStudy .lake/zstd-windows | cmp - Research/Data/KPWire.csv
test "$(find .lake/zstd-windows -maxdepth 1 -name '*.zst' | wc -l)" = 259
for f in .lake/zstd-windows/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
  .lake/build/bin/Pipe zstd 17 16385 < "$f" | cmp - "${f%.zst}.bin"
done
```

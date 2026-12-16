# Retaining an installed book across plain blocks

[ScheduleVectors](../RCompress/Formats/Zstd/Templates/Schedule/ScheduleVectors.lean) creates a chunk whose length is twice the installation price plus ten. All but its last byte equal the origin. The last equals origin plus fifteen. In the four-block test, follow that chunk by [0,255], then 31 copies of 35, then the original chunk again. Neither intervening block should replace the tree. The expected marks are precisely positions three and zero in countdown order.

[KQWireStudy](../KQWireStudy.lean) also includes the empty source, length boundaries, concatenated frames and repeated replacement. It writes paired binary files and [KQWire](Data/KQWire.csv). The following commands use the external codec solely for byte cross-checks, plus the packet-mode Lean reader. Run them after the full build.

```bash
set -eo pipefail
.lake/build/bin/KQWireStudy .lake/zstd-paths | cmp - Research/Data/KQWire.csv
test "$(find .lake/zstd-paths -maxdepth 1 -name '*.zst' | wc -l)" = 255
for f in .lake/zstd-paths/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
  .lake/build/bin/Pipe zstd 17 16385 < "$f" | cmp - "${f%.zst}.bin"
done
```

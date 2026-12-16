# Replaying insured and ordinary choices with external decoders

[RobustVectors](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RobustVectors.lean) closes the complete-frame budget and concatenation arguments. [KRWireStudy](../KRWireStudy.lean) exports 41 expansion witnesses, 36 delayed-tie examples at two caps, two conflicting tails, one positive-premium case and one mixed series. The manifest is [KRWire](Data/KRWire.csv). Every compressed file has a matching plaintext file.

Run the following after `lake build`. The external command checks decoded bytes only.

```bash
set -eo pipefail
.lake/build/bin/KRWireStudy .lake/zstd-risk | cmp - Research/Data/KRWire.csv
test "$(find .lake/zstd-risk -maxdepth 1 -name '*.zst' | wc -l)" = 81
for f in .lake/zstd-risk/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
  .lake/build/bin/Pipe zstd 17 16385 < "$f" | cmp - "${f%.zst}.bin"
done
```

A future implementation should compare the decisions and actual charges at each packet, then check byte regeneration and frame validity. Keep the original local policy as a comparison. The proof establishes the minimax objective and bounds under a single-book model. Native throughput, alignment, memory traffic and end-to-end latency remain open.

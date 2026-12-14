# Can a validated literal cut save a byte query?

Yes, if the caller only needs the decision to forward the
compressed block unchanged. Assume the input is physically
framed and its literal header and declared literal extent
are already known to fit. Retain only this fact, not a
copy of the parsed fields or the offset. The previous
[challenge family](ZstdForecastLower.md) forces at least
six byte queries even with this promise. It still forces
seven for the exact number of bytes saved.

## Query layout

Use zero-based positions. Start by sampling byte zero. If
its low nibble is below 14, query positions one through
three as available and parse the header using those at most
four bytes. Otherwise it is a five-byte header. Query
positions two through four instead. Interpret these three
bytes as the little-endian number t. For regenerated length
N and packed size M the [tag proof](../RCompress/Formats/Zstd/LiteralTagValue.lean)
gives

```text
t = floor(N/4096) + 64M
M = floor(t/64)
N < 16384 exactly when t mod 64 < 4
```

The [position proof](../RCompress/Formats/Zstd/LiteralTagSlice.lean)
derives this directly from the bit grammar. To shorten a
five-byte header at all, both sizes must be below 16,384.
Whether they also fit ten bits does not affect that answer.
Byte one is unnecessary. If the literal header can already
be shortened, the decision is positive. Otherwise inspect
up to two bytes at the exact sequence offset for a count
alias, using the selected count rule.

[SixDecision](../RCompress/Algorithms/SixDecision.lean)
proves the indexed implementation agrees with the block
rewrite for either rule under these preconditions.
[SixSites](../RCompress/Cost/SixSites.lean) proves the
optimal worst-case certificate size for the default rule
and a specific failure if the cut was not checked. Set
byte one of the 17,419-byte witness to zero. The resulting
header fails the minimum regenerated-size test. A blind
six-read query still predicts a change.

## Reproduction and choice

Run `lake exe ZSixStudy`. The [grid](Data/ZSix.txt)
covers 2,582 cuts including 1,164 five-byte headers.
Both count interpretations were compared against the
actual rewrite. The grid contains size transitions, valid
literal cuts with incomplete counts, and count aliases.
Many dummy payloads are not valid Huffman streams.

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/ZSixStudy .research-cache/corpus/*.bin | cmp - Research/Data/ZSixCorpus.csv
```

The [55 existing files](Data/ZSixCorpus.csv) had 807
compressed blocks with 17 five-byte literal headers and
no change decisions. For these data the most important
choice may be to skip normalization when the writer
already guarantees minimality. The six- and seven-query
plans can touch exactly the same physical lines.
This optimization removes a dependency on one byte in
the stated query model. It does not prove faster CPU
execution. If prior validation has already returned the
header values or offset, reuse those directly and account
for the stored fields separately. If no cut guarantee
exists, use the [general detector](ZstdBlockBypass.md).

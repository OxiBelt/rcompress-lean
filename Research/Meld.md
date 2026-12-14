# From a gzip file to one verified member or zlib stream

[MemberCursor](MemberCursor.md) validates an arbitrary nonempty
gzip file once under a cumulative output cap. Use the retained
raw segments, maximum distances and summaries to emit a
single DEFLATE field, a single gzip member and a zlib stream
without a preset. The observable is the entire concatenated
plaintext. Member boundaries, optional fields and names
are intentionally absent in the rebuilt representations.
Keep the original file for applications that require those
observations.

## Pipeline

1. Verify every member from empty history. Data that would
   only be valid in the context of the preceding member
   cause failure. Preserve the full output length as well
   as the wrapped ISIZE.
2. Combine the [two checksum summaries](Inspect.md) in
   input order. Track the maximum of the component reaches.
   [MeldData](../RCompress/Formats/Deflate/MeldData.lean)
   proves these equalities and the token interpretation of
   the resulting joined field. This holds for every
   admissible silent insertion schedule. It uses the
   noninterference of prepended history for a parse that
   already succeeds from empty history.
3. Use direct bit concatenation with adaptation of stored
   gaps for minimum size. Alternatively request the
   [Pareto schedules](JoinSchedule.md) to avoid specific
   bit shifts. Whichever schedule is selected, use the
   original combined summaries and maximum reach.
4. Write the standard gzip opening, field, CRC and ISIZE.
   For zlib choose the least exponential window covering
   the maximum distance, the given level indication,
   no preset, a valid header check and the Adler trailer.
   [MeldFrame](../RCompress/Formats/Deflate/MeldFrame.lean)
   applies the [window theorem](WrapperTransfer.md) to the
   actual joined wire. Even changing the history or the
   claimed output cannot make a smaller legal window
   admit that field. Another parse could have a smaller
   requirement.

The standalone entry point is `Collect.reframe level k bs`.
It returns all three views. `Collect.complete` proves the
same domain of success as the independent gzip file
decoder. [MeldBundle](../RCompress/Formats/Deflate/MeldBundle.lean)
proves the decoded values, both checksums, sizes and
window in `correct` and `allRoutes`. For a scheduled
conversion retain the entries from `Collect.file`, form
`Align.routes (Collect.chunks entries)` and pass any
member of that result and the same entries to
`Collect.render`. The proof requires this pairing.

## Size results

Adding an empty block spends at least ten bits. A later
alignment may absorb part of this cost. Starting a
component at least m bytes later still finishes at
least m bytes later, by induction on its blocks.
[MeldMinimum](../RCompress/Cost/MeldMinimum.lean)
deduces that any schedule with j inserted blocks
costs at least j additional final bytes compared
with direct joining. This comparison includes legal
insertions at arbitrary ingress phases and terminal
fillers. It keeps every original block, including
original empty ones.

For n ≥ 1 input members and P raw payload bytes the
direct size lies between P−(n−1) and P. The difference
is from bit packing. Every member has at least 18
bytes outside its payload. The new wrappers add
exactly 18 or 6 bytes. For the full Pareto frontier
there can be at most five extra bytes per internal
boundary and no initial insertion is needed.
[MeldPrice](../RCompress/Cost/MeldPrice.lean)
therefore gives these guaranteed savings from the
original file, in bytes.

| Output | Direct | Any computed frontier choice |
|---|---:|---:|
| One gzip member | 18(n−1) | 13(n−1) |
| One zlib stream | 18(n−1)+12 | 13(n−1)+12 |

[MeldEdge](../RCompress/Experiments/MeldEdge.lean)
gives a tight example for both columns. Two members
each contain five FF literals in one fixed block.
The 50-byte input has 14 raw bytes. Direct output
has size 32 in gzip and 20 in zlib. A frontier member
with zero shift work and one stored filler has 19
raw bytes, hence 37 in gzip and 25 in zlib. This
bounds the constants uniformly over the modeled class.

## Results and handoff

[Boundary fixtures](Data/MeldCases.csv) cover the
two-member witness, an eight-member empty chain, a
large optional header, and seven window cases up to
distance 32768. Distance 256 needs a 256-byte
window. Distance 257 increases it to 512.
The eight empty members occupy 160 bytes and become
a single 28-byte gzip member or 16-byte zlib stream.
An encoder allowed to delete or reparse those blocks
could do better.

[Corpus fixtures](Data/MeldCorpus.csv) follow the
triple-level and two whole-corpus orders in the
[frontier experiment](JoinSchedule.md). In the forward
order 733662 bytes become 733478 for gzip or 733466
for zlib. The smallest output permitting zero modeled
shifts is 733511 gzip bytes. In the reverse order
it is 733512. The same input components have maximum
distance 32505 in both cases and select window 32768.
The direct and frontier observations have separate
columns. No one schedule is selected universally.

GNU gzip 1.14 and pigz 2.8 each verified their
respective wrapper for 189 output pairs. These comprise
23 direct conversions plus 166 frontier outputs, so the
direct price is checked twice when it also appears in
the frontier. The harness verifies field identity across
wrappers and the minimum window against enumeration of
all eight choices. It rejects a matching cross-member
distance, a short budget, truncated input, a bad trailer,
empty input and trailing bytes.

For a future port, keep the validated member records
immutable through the planning and emission phases.
Compute combined checksums once and reuse them even
if comparing several plans. Avoid paying for both
wrappers when only one is requested. Do not infer a
time improvement from wrapper savings. Some input
series can be decoded independently in parallel.
A single output stream may remove that scheduling
opportunity, and an application may prefer the
original indexing or individual checksums.

Reproduce from the [gzip fixtures](Corpus.md) in Bash.

```bash
set -eo pipefail
lake build MeldStudy Pipe
lake exe MeldStudy .lake/meld | cmp - Research/Data/MeldCases.csv
for f in .lake/meld/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
  .lake/build/bin/Pipe zlib 8 66053 < "${f%.gz}.zz" | cmp - "${f%-*}.bin"
done
export LC_ALL=C
.lake/build/bin/MeldStudy .research-cache/meld-fixtures | cmp - Research/Data/MeldCases.csv
.lake/build/bin/MeldStudy .research-cache/meld-corpus .research-cache/corpus/*.bin | cmp - Research/Data/MeldCorpus.csv
for f in .research-cache/meld-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
  pigz -dc < "${f%.gz}.zz" | cmp - "${f%-*}.bin"
done
```

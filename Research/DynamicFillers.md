# Complete dynamic fillers with prescribed opening bits

The [dynamic lower bound](DynamicMinimum.md) rules out
dynamic blocks as the shortest unrestricted aligner.
However, the left operand of an aligned splice can
have **nonzero unused high bits** in its last byte.
If those bits begin an empty nonfinal dynamic block,
reusing the entire byte calls for a filler whose first
bits are constrained. There can be at most seven such
bits. BFINAL and BTYPE fix the first three, leaving at
most four low bits of HLIT to choose independently.

## A rectangular family

For every v from 0 through 15 and every e from 0
through 7, [FillerBook](../RCompress/Formats/Deflate/FillerBook.lean)
supplies an empty complete-profile block of length 90+e
whose HLIT is v. Transmit 257+v literal/length entries,
with 241+v zeros and sixteen entries of width four.
The active slots include the end marker for *every*
v in this range. Its canonical numeral is 15−v in
four bits, emitted most significant bit first. Send
one zero distance width. The data alphabet is complete.

Describe the initial zeros by two commands 18
with extras 117 and 102+v. After the sixteen fours,
use direct zero. The four active code-length symbols
are 16, 18, 0 and 4. Transmit all twelve fields through
symbol four, including zero lengths for inactive leaves.
This costs 50 bits before the width commands and 53
including the block opening. Let R be the number of
16 commands and D the number of direct fours.
The ordered tuples below are code widths in that
four-symbol order.

| e | Widths | D | R | Repeat extras |
|---|---|---:|---:|---|
| 0 | 1,2,3,3 | 1 | 3 | 2,2,2 |
| 1 | 1,3,2,3 | 1 | 3 | 2,2,2 |
| 2…7 | 2,3,3,1 | e+2 | 2 | max(0,5−e), 8−max(5,e) |

These scripts spend 33+e command bits. Add 53 opening
and metadata bits and four terminating bits to obtain
90+e. [FillerMore](../RCompress/Formats/Deflate/FillerMore.lean)
proves the first seven bits are 0,0,1 followed by
the low four bits of v in wire order. For a starting
position p, setting e to padding(p+90) ends at a byte
boundary. [FillerOptimal](../RCompress/Cost/FillerOptimal.lean)
proves no aligned sequence beginning with a complete
dynamic block can be shorter. This minimum covers all
complete-profile dynamic programs. The alternative
canonical policy that allows incomplete trees has
a different bound.

## Why three code-length alphabets?

Fix the four leaves, the two long zero commands,
the combined run of sixteen fours, a direct zero
at the end and all twelve fields. Every complete
four-leaf tree has depth at most three. If the
prices in the specified order are A, B, C and D4,
the command cost must be

    14 + 2R + 2B + D×D4 + R×A + C.

Require D ≥ 1 and D+3R ≤ 16 ≤ D+6R. Enumerate all
13 possible Kraft-complete width assignments and all
feasible count pairs. No one assignment can reach two
of the targets 90, 91 and 92.
[FillerFamily](../RCompress/Cost/FillerFamily.lean)
proves a lower bound of three alphabets in this
restricted choice problem. The explicit scripts
prove sufficiency. [The counts](Data/FillerCensus.csv)
record pairs, ignoring different orderings or repeat
extras with the same prices. Other data alphabets or
command grammars would require another minimum proof.

## Direct bounded emission

[FillerWords](../RCompress/Algorithms/FillerWords.lean)
bypasses metadata serialization, table construction and
entropy coding for this family. Write two intact fields
to a 64-bit pending reservoir, in each case low bit
first. The first has 56 bits. Its constant part comes
from one of the three codebooks. Add 8v to fill the
HLIT position. The next field has 34+e bits. Insert
the variable second long-run extra at offset 8 for
e = 0 or 10 otherwise. The e ≥ 2 row places the two
16 codewords with extras followed by the zero leaf
starting at offset 19+e. Its fixed contribution in
that field is 0x311 before adding the extras at
relative offsets two and six. Finally place the
four-bit reversal of 15−v at offset 30+e.

The kernel verifies equality against the independent
bit construction at all 128 combinations and checks
the numerical field limits. The two pushes preserve
an arbitrary valid writer state and fit its pending
capacity after any needed byte drain. The earlier
[load bound](Splice.md) gives exactly two insertions
for this length at every starting phase. This counts
field insertions, excluding arithmetic, source reads,
word preparation, drains and output. Actual native
latency remains unknown. These constants encode
nonfinal blocks. A later final block is required.

## Reproduction

[The vector table](Data/FillerVectors.csv) supplies
the two input parameters, incoming phase, both field
values and final raw byte count. The test creates a
nonfinal fixed block of repeated FF literals to reach
the desired phase and appends a final fixed literal
2A after the aligned empty dynamic block. Both the
bit oracle and the strict reader agree with the packed
emission. GNU gzip 1.14 and pigz 2.8 each decoded all
128 wrapped inputs byte-for-byte.

```bash
set -eo pipefail
lake build FillerStudy
lake exe FillerStudy --census | cmp - Research/Data/FillerCensus.csv
lake exe FillerStudy .lake/fillers | cmp - Research/Data/FillerVectors.csv
for f in .lake/fillers/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
done
.lake/build/bin/FillerStudy .research-cache/filler-vectors | cmp - Research/Data/FillerVectors.csv
for f in .research-cache/filler-vectors/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
  pigz -dc < "$f" | cmp - "${f%.gz}.bin"
done
```

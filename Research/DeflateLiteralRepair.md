# A strict one-literal repair removes the growth

Consider an accepted compatible parse and a dynamic
book capable of spelling every 258 as the experimental
form of 284. For each such match with distance d,
send a strict copy of length 257 at the same distance,
then send the missing final byte as a literal.

## Replay

[LastLiteral](../RCompress/Algorithms/LastLiteral.lean)
traverses the original output beside the token sequence.
Advance the output cursor by the original length.
For a length-258 copy the new literal comes from
relative position 257, counting from zero. If using
a retained history h instead, the equivalent position
before the copy is

```text
length(h) − d + (257 mod d).
```

This includes overlap when d ≤ 257. No unresolved
output dependency is needed to fetch the byte.
The shorter copy and literal reconstruct the same
history at the next original token. The proof holds
for arbitrary histories under the DEFLATE limits.

[LastAvailable](../RCompress/Formats/Deflate/LastAvailable.lean)
proves necessary and sufficient availability of the
modified token list in the same book. All exposed
literal values must have positive widths. The list
grows by exactly one token per 258. A caller receiving
only compressed syntax needs either the referenced
bytes or an independent proof of those literal values.
A match can refer to a byte never sent as a literal
in this block.

## Cost

Code 284 keeps its code price, the distance is unchanged,
and the five length bits now carry value 30 in place
of 31. [EndpointCharge](../RCompress/Cost/EndpointCharge.lean)
derives the exact extra body cost against the all-alternate
reference. It is the sum of the literal widths and
is bounded by 15 bits per replacement. This requires
the support check to give a legal output. An encoder
can score this repair in the same scan that reads the
original matches. It can compare the added bit and
token charges with those of [retaining the original
parse and editing the tree](DeflateDonorBest.md).

## The counterexample revisited

On the [unbounded fixed-token family](DeflateUnbounded.md),
all literals and all copied bytes belong to 0 through 13.
[ReparseScript](../RCompress/Experiments/ReparseScript.lean)
proves this invariant and verifies that the concrete merged
book can send every such byte in at most 14 bits.
[RepairLimit](../RCompress/Cost/RepairLimit.lean) proves
the resulting ordinary stream correct with at most two
extra bytes compared with the compatible reference
using that book and the same header. Thus a large cost
for an unchanged parse does not establish an unbounded
penalty after local reparsing.

`lake exe DSmallStudy .lake/dsmall` checks 52 dense
cases from distance one through 32,768 and one through
eight repeated matches. The 256 possible one-byte seeds
in the restricted book give 14 successes and 242 blocked
repairs. The harness also sends [seven complete strict
files](Data/DSmall.csv). At k = 16 the result is
131,078 bytes before the wrapper, against 131,077
for the compatible reference and 131,080 for strict
training with the old tokens. The outcome depends on
which moves the comparison allows.

```bash
set -eo pipefail
lake exe DSmallStudy .lake/dsmall | cmp - Research/Data/DSmall.csv
for f in .lake/dsmall/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```

The main experiment uses exactly one replacement.
No assumption of mixed-mode interoperability is
necessary to read the edited strict files.

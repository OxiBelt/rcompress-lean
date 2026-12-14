# Converting compatible inputs to strict DEFLATE

## Preserve the exact token sequence

Start with a [compatibility transcript](DeflateAliasStream.md).
Partition it at the original block boundaries. Keep one
block per record, even for empty blocks. Each record has
one or two possible strict encodings.

- Fixed codes are always available. They can spell every
  length and distance admitted by either reading. A stored
  block can be represented as a sequence of literals.
- Stored records can also retain their data, adjusting
  alignment after previous edits.
- Dynamic records can retain their original **header bits**
  if their trees permit every token under the strict rule.
  This is equivalent to having a 285 leaf or no length-258
  copy. In a kept body use 285 for every such match.

[AliasReady](../RCompress/Formats/Deflate/AliasReady.lean)
derives these conditions from successful parsing.
[AliasMenu](../RCompress/Formats/Deflate/AliasMenu.lean)
constructs a menu and connects each choice to the [ordinary
block writer](Splice.md). This preserves history and
output credit for accepted inputs. The distance-one examples
require a preceding seed and cannot be parsed as independent
raw matches at empty history.

## Global optimum without a phase table

At each boundary keep only the piece with the earliest
absolute ending bit position. Every piece has a monotone
end position as a function of its start. This is immediate
for constant bit lengths. In the stored case the first
three bits are followed by rounding up to the next byte,
then a constant-size count and payload. Rounding can erase
a saving but cannot invert this order.

[AliasPlan](../RCompress/Algorithms/AliasPlan.lean)
proves domination of every combination, even comparing
paths with distinct initial positions. [AliasPlanCost](../RCompress/Cost/AliasPlanCost.lean)
transfers minimum bits through final byte rounding and
proves a strict stream for every accepted script. It is
linear in record count for **selection** with measured
candidate spans. The reference computes the candidate
bodies eagerly. Bit lists, token materialization and
the [parser costs](DeflateAliasStream.md) remain separate.

## Guarantees and limits

[AliasConvert](../RCompress/Formats/Deflate/AliasConvert.lean)
provides a syntax-only operation and a checked one. Keep
transformation separate from validation. Given a successful
compatibility read, the resulting strict reader consumes
the converted bytes with exactly the same output and
remaining suffix. [StrictRepair](../RCompress/Cost/StrictRepair.lean)
exhibits a same-length baseline for every already-strict
input, hence the optimizer cannot enlarge it. That statement
does not cover extra spellings.

`lake exe DBridgeStudy` compares the greedy minimum with
exhaustive serialization of all choices. The [110 cases](Data/DBridge.csv)
gave 338 schedules. The selected output was shorter in
100 cases, equal in one and longer in nine. All 16
already-strict inputs respected the nonexpansion theorem.

For 512 copies of length 258 following one seed, a tree
without symbol 285 yielded 466 bytes on input and 836
after conversion. The only available strict option was
fixed coding. Under the book preferring 285, replacing
the deliberately long spelling reduced 1,372 bytes to
156. In either case the message is 132,097 bytes long.
This decision applies only to the supplied menu. A new
dynamic tree can give much shorter results.

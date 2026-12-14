# Which spelling of length 258 is cheaper?

This applies only when an application explicitly selects
the [extra spelling](DeflateLengthAlias.md). Retain the
same dynamic codebooks, parse, distance data and output.
The strict writer still uses symbol 285.

Let x and y denote the widths of leaves 284 and 285.
Zero indicates absence. After checking the distance leaf
and range, the two candidates cost x+5 and y, respectively,
plus exactly the same distance price. The comparison uses
the active widths, not their numeric symbol order.

| State | Choice |
|---|---|
| Both absent | No single token for this match |
| Only 284 present | Alternate required |
| Only 285 present | Ordinary required |
| Both present | Use the alternate iff x+5 < y |

[AliasWidth](../RCompress/Formats/Deflate/AliasWidth.lean)
derives the two possibilities from the wire relation.
[AliasChoice](../RCompress/Formats/Deflate/AliasChoice.lean)
minimizes bits for every spellable item and proves readback
with every suffix. The implementation is total for use in
proved encoders. Do not call `pick` on unvalidated input
and interpret a returned list as establishing availability.

[AliasFee](../RCompress/Cost/AliasFee.lean) uses the
15-bit maximum width. When both are active the alternate
can save at most 9 bits or cost at most 19 extra bits.
[AliasEdges](../RCompress/Experiments/AliasEdges.lean)
attains both on complete, writable trees. Use widths 2
through 14 once, a 15 for the end marker and either
(1,15) or (15,1) for the last two symbols. The sum is
a full tree. A separate complete example supports only
the end marker and 284 in the literal/length book.
It cannot carry a length-258 token under the ordinary
rule. A history seed is necessary before such a match.

## Enumeration

Run `lake exe DPriceStudy`. Fill the remaining Kraft
capacity by its binary decomposition, including the
mandatory end marker. Reserve two width-one leaves
when both final symbols are absent. This constructs one
candidate alphabet for each pair of widths 0 through 15.
Check its tree rule, enumerate both usable item encodings
with distance one, run the decoder and compare the selected
length with exhaustive choice.

The [census](Data/DPrice.csv) has 255 accepted pairs.
Two width-one leaves leave no capacity for the end marker.
The all-zero pair has no representation of 258. Of the
other 254, fifteen require the alternate. In a further 45
it strictly saves bits, with 165 bits saved in total when
pricing one occurrence per such pair. The ordinary form
wins ties. There is no workload distribution behind these
frequencies.

The decision can be made once per block, before coding
any matches. No new table is needed beyond the existing
length and distance codes. An application requiring strict
interoperability must not select the extra spelling for a
smaller price. Whether a decoder accepts an alias and
whether a writer should emit it are independent policies.

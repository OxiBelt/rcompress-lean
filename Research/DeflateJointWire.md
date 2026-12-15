# Exact bit paths for selected DEFLATE blocks

## Wire witness

`Spelling` in [JointWire](../RCompress/Formats/Deflate/JointWire.lean) augments the [fixed-stream grammar](../RCompress/Formats/Deflate/Single.lean)
with the concrete tokens and number of consumed bits. It
requires the independent body relation and overlapping
expansion. A final partial byte permits arbitrary high
padding of length less than eight bits. Forgetting the
extra witnesses gives exactly the original grammar.
`Spelling.size` proves both the consumed bit count and
⌈bits/8⌉ stored bytes, independently of the choice of pad.

The [selected solutions](DeflateFusedParse.md) are serialized
by the existing 64-bit packed writer. They decode at sufficient
credit with a supplied preset or via the raw reader with no
preset. Prefix decoding preserves any appended bytes. The
direct plan also supplies the original input to any left-fold
consumer. This last proof concerns the selected logical
operands. The packed wire still carries the original distances.
An implementation must derive any changed addresses from
those decoded tokens.

## Checks

[FWireStudy](../FWireStudy.lean) emits every span-selected witness on six sources,
six widths and four history limits. It checks the fixed
reader, prefix reader with a three-byte suffix, the strict
reader when no preset is used and the direct-plan consumer.
For nonempty data it also tests a one-byte credit shortfall.
The 194 blocks use 13,284 consumed and 732 padding bits in
1,752 bytes. Reproduce [FWire](Data/FWire.csv) with `lake exe FWireStudy | cmp - Research/Data/FWire.csv`. Equal packed lengths
can hide different issue counts even for different bit prices.
Recompute Pareto efficiency after rounding.

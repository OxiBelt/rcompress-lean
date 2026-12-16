# Select an exact offset planner per workload

## Decision and scope

[PriceFrames](../RCompress/Formats/Zstd/Reverse/PriceFrames.lean) accepts a total query-dependent choice between
the [detailed](ZstdGroupedPlanner.md) and
[reduced](ZstdPriceSelection.md) pricing strategies.
Each choice includes a cutoff for local list pruning.
For every positive issue width and source of at most
131,072 bytes both strategies have the same attainable
efficient frame prices at a given candidate depth.
Full depth yields the exact optimum in the
[one-block grammar](ZstdChoiceFrames.md). Distinct
optimal traces can emit [different bytes](ZstdMergeAmbiguity.md).

This construction prices a standalone, dictionary-free
frame from the standard repeat history. Literal storage
uses raw or run coding. Sequences use predefined tables.
A compressed payload competes with both types of plain
blocks. Both window rules and the HTTP window cap hold
for the produced frame. The wider decoder accepts more
forms than this generator explores. A continuation
requiring a particular repeat endpoint or different
entropy tables changes the optimization problem.

## Implementation handoff

1. Generate candidate distances from the bounded index.
   At each visited distance admit every legal match
   length. Apply the decoder history allowance. The
   [closure proof](ZstdMergeGrammar.md) uses the ability
   to retain a longer match at that same start.
2. Traverse source positions backwards using the
   circular storage horizon. Keep the existing length
   and header state, accumulated scaled price and
   direct decoder price and room. Use enough arithmetic
   width for all cost calculations. Retain an independent
   predecessor trace for the original tokens.
3. Deduct the precharged explicit offset component.
   The fee includes the logarithm and any nonterminal
   update. Apply the [three-entry transition](ZstdDeferredLedger.md)
   and add its payments. For reduced pricing also apply
   [both normalizations](ZstdPriceNormal.md) and add
   their payments. Reset inherited literal status at
   each copy. Repeated literal runs need only one
   offset-status update.
4. Use the [56-bit lossless layout](ZstdDeferredWidth.md)
   for the full pending component or the
   [54-bit price observation](ZstdPricePacked.md) for
   the reduced one. Both depend on a fixed distance
   allowance. Include the other length-state fields in
   equality. Route comparable proposals to the same
   comparison group and perform the original full test
   there. Preserve occurrence positions and the right
   fold's tie behavior if exact output order matters.
5. Settle the root at the entering anchor. Remove
   dominated scaled prices, divide by eight and remove
   dominated byte prices again. Retain every remaining
   workload-specific byte and issue alternative. No
   selected parse has adjacent copies of equal distance.
   [Fusion](ZstdMergeCharge.md) proves that every such
   path loses at least one byte without sacrificing
   its schedule.
6. Emit from the retained tokens. Advance the anchor
   with actual distances and generate the values
   prescribed by the [attainment theorem](ZstdAnchorAttainment.md).
   Recompute the actual terminal history. The reduced
   price state is insufficient for reconstructing tags.
   Compare against the minimum plain payload, then
   build the fixed header and final block.
7. Verify decoded bytes, terminal state and exact frame
   length. Recheck insufficient output credit and
   history window boundaries. The tests below provide
   external examples. For independent exhaustive
   checks use [the original product](ZstdChoiceOracle.md)
   at short lengths. Compare complete price sets before
   comparing representatives.

## Evidence and negative cases

[IWireStudy](../IWireStudy.lean) chooses reduction at input length sixteen or
more, using cutoffs eight and sixteen by width. It
also evaluates the opposite policy at cutoff twelve.
The study uses these parameters to exercise both
branches. It does not recommend a deployment threshold. All 30 individual cases agree on price
sets, covering ten raw, three run and seventeen
compressed choices. The 527-byte concatenation
recovers 362 bytes. Reproduce [IWire](Data/IWire.csv) and the separate
Zstandard 1.5.7 replay with the following commands.

```sh
set -eu
lake exe IWireStudy .lake/zstd-price-vectors | cmp - Research/Data/IWire.csv
for f in .lake/zstd-price-vectors/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

Preserve the [failed explicit-first strategy](ZstdOffsetTradeWitness.md),
the [linear optimism deficit](ZstdAnchorRelaxation.md)
and the [grouping overhead cases](ZstdPriceStress.md)
as regression fixtures. A state reduction can increase
comparisons, and the grouped implementation needs extra
working memory. The model covers abstract operation
counts and physical sizes. Native throughput, cache
behavior and production integration remain open.

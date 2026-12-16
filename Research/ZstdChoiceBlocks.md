# Admit the best physical repeat blocks

## Cut before serialization

Every legal schedule must issue enough groups of at
most w outputs to write the source. The direct immediate
schedule attains this bound for both plain encodings.
Choose the least expensive raw or run payload first.
A compressed payload at least that long cannot improve
either coordinate. A smaller one automatically fits the
block limit if the source does.

[ChoiceBlocks](../RCompress/Formats/Zstd/Reverse/ChoiceBlocks.lean) proves this argument using independent specifications
for all plain shapes, expansions, repeat assignments and
direct schedules. It preserves the incoming tree and
applies the repeat and sequence-table updates of the
actual selected commands. The repeat field of the query
sets the entering triple. A caller chaining blocks must
supply the triple returned by the preceding block.

## Reproduction

[YBlocksStudy](../YBlocksStudy.lean) checks [YBlocks](Data/YBlocks.csv) at widths two, four and eight.
All binary sources through length seven contribute
328,235 compressed products across 765 requests. Their
efficient physical prices are plain. Period-four sources
of lengths 11, 13, 15 and 16 contribute 18,117 assignments
with the direct minimum schedule computed once per
parse. All 15 efficient prices there use compressed
blocks. Run `lake exe YBlocksStudy | cmp - Research/Data/YBlocks.csv`.

The additional three wire bytes are common to all
blocks. Escaping to a plain block can change the state
seen by a later block. Use this optimization on a single
terminal objective. A continuation with state-dependent
charges needs a separate dominance proof, even if every
individual output is valid.

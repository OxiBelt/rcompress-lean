# Rule out every unrealizable fine-price winner

## Make a relaxation exact at its optimum

The search is deliberately allowed to evaluate paths
whose offset prediction cannot be encoded. For any
such path, [fold the tokens](ZstdMergeCopies.md).
The bounded graph [retains the folded route](ZstdMergeGrammar.md),
the [decoder schedule](ZstdMergeProgram.md) remains
legal and the [predicted price falls](ZstdMergeGroups.md)
by at least one full byte. A strict decrease of the
rounded price implies a strict decrease before rounding.

[DeferredPrices](../RCompress/Formats/Zstd/Reverse/DeferredPrices.lean) turns this into a contradiction with a winning
fine-price row. This part of the argument needs no
inequality between the first two repeat slots. Actual
attainment on every surviving normal path will use
that condition.

[UNormalStudy](../UNormalStudy.lean) exercises binary strings of lengths seven,
eight and nine at width four. It retains 96 obstructed
paths as negative test inputs. Every one strictly
improves by coalescing, including the fourteen whose
predicted price was below every realization. None of
the 934 selected results is obstructed. Reproduce
[UNormal](Data/UNormal.csv) with `lake exe UNormalStudy | cmp - Research/Data/UNormal.csv`.

The optimization can omit offset branching without
a separate correction pass on selected tokens. This
conclusion depends on the exact graph coverage and
entropy inequality. Applying the same prediction in
a graph that omits merged matches requires new proof.

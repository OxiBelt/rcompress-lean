# Skip real parser rows without touching stale witnesses

[LearnedSkipping](../RCompress/Formats/Deflate/Learned/LearnedSkipping.lean) connects the [sparse cache](LZSparseHistory.md) to the
[reference trace](DeflateLearnedTerminal.md). Raw slot data is
consulted only after checking the bitmap. A missing mark has the
same effect as looking up an empty suffix. Disabled edges produce
no proposals. The rest of the graph fits the shortened horizon,
so all enabled reads have the proper values.

Induct on the length of a clear interval. At each position the
clipped current bitmap remains disjoint from support, and therefore
every possible offer is empty. Advance with a virtual empty update
and use the bulk shift law. The initial terminal row is excluded.
Skipping is safe even if an outdated slot would contain a cheaper
witness.

[JSparseWorkStudy](../JSparseWorkStudy.lean) compares the sparse and materialized arrays after every
ordinary update and every jump. The successful copy-only case has
36 zero bytes following a preset. The mixed source introduces an
unsupported byte between two runs. Reproduce [JSparseWork](Data/JSparseWork.csv) with `lake exe JSparseWorkStudy | cmp - Research/Data/JSparseWork.csv`.
The sparse approach avoids both evaluating the skipped recurrence
and writing the corresponding empty lists. It can retain stale
object references until overwrite.

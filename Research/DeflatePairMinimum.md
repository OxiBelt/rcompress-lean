# Certify the minimum against a second exact optimizer

[PairMinimum](../RCompress/Formats/Deflate/Coupled/PairMinimum.lean) defines a restricted optimum by attaining the price
with a two-bit body and comparing against all spellings with
that same body length. The [lower bound](DeflateGapPrice.md)
and [constructive upper bound](DeflatePairCosts.md) meet.
This also gives a minimum over any complete description of
the constructed books.

The general [fixed-book optimizer](../RCompress/Formats/Deflate/PackedColumns.lean)
cannot exceed the constructed header. Any cheaper description
from that optimizer could be joined to the same body, violating
the lower bound. This proves equality without assuming the two
algorithms enumerate scripts in the same order.

[KCOracleStudy](../KCOracleStudy.lean) runs the full solver separately. [KCOracle](Data/KCOracle.csv) records the
two lengths, chosen table and a bit-equality flag. Treat a
change of spelling as a distinct compatibility question if
an external application requires deterministic regeneration.
The constant-size construction replaces full search only on
the input class proved here. Reproduce with `lake exe KCOracleStudy | cmp - Research/Data/KCOracle.csv`.

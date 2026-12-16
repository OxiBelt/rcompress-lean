# Search with two minimal header indices

## Eliminate count distinctions during the search

Initialize the two [header indices](ZstdResidualLedger.md)
at zero counts with the whole source available. Each token
moves the delayed entropy state, pays any raw literal charge
and deposits the two header rises. Both initial fees are
eight bits. Pay their sum on close with the last outstanding
entropy bits. Thus the running ledger needs no negative start.

[ResidualSolver](../RCompress/Formats/Zstd/Joint/ResidualSolver.lean) proves that every valid suffix fitting the original length
has exactly its canonical position and that the charged amount
plus sixteen equals the reference committed bits and both
current header fees. The final charge is exactly the earlier
[scaled amount](ZstdStoredTariff.md). Full search therefore
has [physical oracle](ZstdStoredOracle.md) price-set equality.
Position is explicit for the generic machine. In a specialized
implementation it is constant across each row.

## Row comparison

[ZTinyStudy](../ZTinyStudy.lean) checks all legal token paths for eight sources at
two widths. Across 2,232 prices both machines match the
serializer. The complete tables retain 2,971 and 1,424
labels respectively including boundary rows. The latter is
strictly smaller in 58 rows. The two solvers agree on all
17 final price pairs, and the compact witnesses replay.
Reproduce [ZTiny](Data/ZTiny.csv) with `lake exe ZTinyStudy | cmp - Research/Data/ZTiny.csv`.

A smaller label count can still come at a higher per-step
cost. Each transition performs two classifications plus two
increment calculations. It remains important to price these
against the savings in insertions and follow-on proposals.

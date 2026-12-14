# Independent checks on the two-training result

## Explicit schedules

A 258-byte match can contribute either the ordinary length
or a price-only proxy of length 257. At other positions
allow only the original token. [AliasSchedule](../RCompress/Oracle/AliasSchedule.lean)
enumerates the Cartesian product, retaining a separate
entry for each mixed schedule. There are exactly 2^m
entries for m copies of length 258.

[AliasTranslate](../RCompress/Oracle/AliasTranslate.lean)
proves equality of the attainable cost sets for any
fixed data books. Every compatible body determines one
of the enumerated assignments at the same bit length.
Every assignment supported by the books can be lifted
to a compatible encoding of the original parse at the
same cost. All lengths, distances and end codes are
accounted for. This is a price correspondence. The
shorter lengths in the proxy need not reproduce the
original output.

[AliasMinimum](../RCompress/Oracle/AliasMinimum.lean)
trains fresh optimal books for each assignment and takes
the least price. It proves attainment and the lower bound
against all compatible bodies without the two-mode
reduction. The exact minimum then agrees with the
[optimized histogram algorithm](DeflateAliasTraining.md).
[AliasSearch](../RCompress/Cost/AliasSearch.lean) proves
that N tokens give (N+1) × 2^m literal or end events
across the table. The optimized literal-training count
is strictly smaller precisely from m = 2 onward. The
oracle materializes a list of schedules. The event
count excludes repeated evaluations by a minimum
reduction and the work of solving the individual trees.

## Independent seven-position search

[AliasCompact](../RCompress/Oracle/AliasCompact.lean)
does not invoke package-merge. Label the slots 0 through
6 with four distinct literals, end, 284 and 285. Assume
positive frequencies of the four literals and length 257.
All copies have distance one and cost one distance bit.
Use the shared [Kraft enumerator](../RCompress/Oracle/TrainingRows.lean)
for exact mass 32,768, depth at most 15 and the required
support. Its prefix-code arithmetic applies across formats.
No Brotli commands or code-length costs enter here. Even
an unused 285 can be present. [The depth bound](../RCompress/Prefix/LeafBound.lean)
proves that a complete seven-position code needs no
depth beyond six.

Independently generate all Boolean spelling schedules.
Add the weighted cost of the four literals, one end,
all length codes, the five extra bits for each use of
284, and the fixed distance bill. The oracle is exact
for this finite model. The connection of these seven
coordinates to DEFLATE is checked by realizing the
winning vector in the original symbol positions and
reading the body including a 17-bit suffix.

## Evidence and limits

`lake exe DOracleStudy` runs six frequency profiles with
zero through six long matches. For each it also compares
the cheapest all-ordinary cost against strict training.
The [42 workloads](Data/DOracle.csv) contain 762 explicit
schedules and 3,334,464 schedule and tree pairs. Both
oracles agree with the optimized algorithm throughout.
Ten workloads save one bit each over strict assignment.
There are 154 minimizing pairs, none mixed. Enumerating
these inputs alone cannot exclude a mixed minimum on
another workload. This comparison prices bodies only.

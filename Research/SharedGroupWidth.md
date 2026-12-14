# Exactly 68 bits for an extensible common-cut summary

## Three interfaces

The context is a group of [clients](SharedCutTest.md) using
one LZ dictionary of known size D ≤ 2^62−16. Each client
supplies its valid window and compact budget. Count fixed-width
persistent payload bits. Setup, alignment, D, the buffers,
per-client reports and the code performing the queries are
outside this charge.

| Required operation | Minimum bits |
| --- | ---: |
| Return the final largest admissible cut | 62 |
| Decide arbitrary common cuts | 68 |
| Return just the maximum after arbitrary further client additions | 68 |

These minima are for the address decision model, including
synthetic positions. They do not assert an information lower
bound for a particular distribution of real dictionaries.

## Upper bound

By [normalization](SharedIntersection.md), the largest cut M
and the interior constraint represent the entire response
function. Use M for the high 62 bits. Store a six-bit tag at
the low end, zero for blocked, one for unrestricted, and i−8
for a required exponent i. Even an input exponent of 62 fits
the field although it permits no increase. Reconstruct with
cap M and a free endpoint.
[GroupWord](../RCompress/Core/GroupWord.lean) proves
query equivalence. [GroupCombine](../RCompress/Algorithms/GroupCombine.lean)
proves that decoding two generated summaries, intersecting
and repacking gives exactly the same word as reducing all
their clients. This includes ties at the maximum. The final
result alone fits its 62-bit field. These conclusions apply
to generated words, with no permission to trust arbitrary
unused bit patterns as certificates.

## Lower bound

Fix D at its largest value. For every i from 10 through 55
and each integer M in `[2^56, 2^62−2^56)`, use one static
address with position S(i)+M and distance S(i)+D+1,
where S(i) is the declared size 2^i−16. This gives cap M
and a free endpoint. Below M the positive cuts are exactly
the gaps from exponent i.

Different M values are separated by testing the larger
maximum. For fixed M, test 2^i. This is strictly below M
and belongs to exactly one exponent. The resulting
46 × (2^62−2^57) = 205,508,258,196,170,473,472 distinct
patterns exceed 2^67. [GroupWitness](../RCompress/Cost/GroupWitness.lean)
proves the predicate for the constructed site and
[GroupMinimum](../RCompress/Cost/GroupMinimum.lean) supplies
the injection lower bound. Generalizing the one-site formula
before instantiating the largest dictionary avoids an
expensive proof reduction on the large constants.

## Why future additions matter

For any tested c, add a client with no static references
and a retained LZ floor D−c. Its set of accepted cuts is
exactly zero through c. Query the new maximum. It equals
c exactly when c was previously feasible. Consequently any
summary sufficient for maximum queries after one arbitrary
new client must also distinguish the family above. For
a final-only summary the probes alone realize D+1 possible
maxima, exceeding 2^61. [GroupProbe](../RCompress/Cost/GroupProbe.lean)
checks both reductions.

## Execution

`lake exe BMinStudy` tests [257 cut levels](Data/BMin.csv)
per original exponent including both extremes. It compares
the packed query to direct address enumeration over all
53 targets, then appends each probe by both the word merge
and full reduction. All 106,398 queries agreed across
11,822 sample keys. The quantities are arithmetic positions.
The experiments do not allocate an exabyte dictionary.

A future implementation could store one 64-bit quantity
and a separate nibble, pack two summaries in 17 bytes, or
use wider aligned cells. The minimum counts information,
not the cost of accessing unaligned records. Keep the
final-only field if the caller will never merge summaries.

# Forty bits for the price envelope

## Representation contract

The [slope maximum](DeflateSlopeMaximum.md) allows
a tighter layout than independent fields. Define
an envelope of records, independent of particular
data books.

- The disabled answer is either absent or in 0…2,226.
- The enabled row is either absent or starts at a
  price a with first difference t in 0…26 and
  8t ≤ a ≤ 2,226−69t. Five more differences follow,
  each between zero and the preceding difference.

All actual response tables belong to the envelope.
The converse is unnecessary and is not assumed.
In particular, the envelope allows combinations of
failure states that cannot occur together on a
real price table.

## Enumerative packing

For a given t there are 2,227−77t choices of a.
Five weakly decreasing differences in 0…t give
binomial(t+5,5) possible tails by [the existing
count proof](../RCompress/Core/StairBinomial.lean).
Let V(t) be this binomial and O(t) the sum of
(2,227−77j)V(j) over j from zero to t−1.

[CurveOrder](../RCompress/Core/CurveOrder.lean)
orders the 27 bands by t. [CurvePacking](../RCompress/Algorithms/CurvePacking.lean)
uses the following index inside the enabled range.

```text
O(t) + rank(tail) + V(t) × (a−8t)
```

The disjoint intervals fill [0,463064112). Use zero
for absence and add one to the enabled index. Apply
the same convention to the disabled answer. Store
the latter in the low radix 2,228. The total space is

```text
2,228 × (463,064,112 + 1) = 1,031,706,843,764
2^39 < 1,031,706,843,764 ≤ 2^40.
```

[CurveEnvelope](../RCompress/Cost/CurveEnvelope.lean)
proves the bounds and reconstruction.
[CurveRanks](../RCompress/Cost/CurveRanks.lean) proves
the inverse on every in-range key and uses this
numbering to exclude 39-bit injective codes for the
**entire record envelope**. The writer and reader use
a `BitVec 40`. For the actual DEFLATE workload it is
an upper bound. There is no 40-bit lower bound for
reachable headers here. Keys outside the specified
range have no representation contract.

## Reproduction and cost

`lake exe DZRankStudy` checks each band at its first
and last base prices, positions near the endpoints
and the midpoint. The [2,620 tests](Data/DZRank.csv)
also vary disabled codes. It separately checks every
disabled code paired with absence and the two extremes
of the entire mixed-radix range. Finally, all 512
short-price triples on the sharp input recover the
correct results at all eight arguments.

A port can store the 28 cumulative offsets and 27
strides. Decode the disabled answer with one quotient
and remainder. The simple reference scans downward
for the enabled band. Binary search on the same sorted
array is another option. Decode the tail using the
[ordered sequence search](../RCompress/Algorithms/StairDecode.lean).
Keep the distinction between a five-byte stored field
and the integer width used for arithmetic. Overhead
for searching and division can outweigh storage savings
on frequently accessed rows.

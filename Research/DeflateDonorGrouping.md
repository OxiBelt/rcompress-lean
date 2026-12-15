# Sharing DEFLATE metadata searches across donor choices

The [two-book construction](DeflateTwoBooks.md) changes selected
literal/length depths to allow an alternative spelling of length
258. Pricing every edited alphabet separately can spend substantial
work on identical header subproblems. Factor the search into a
body charge that may change and a header charge invariant within
a class. All optimality claims here use the existing opt-in variant
and its specified edit and header families.

## Which counts are sufficient?

[DPartsModel](../RCompress/Formats/Deflate/DPartsModel.lean)
defines equivalence by equality of the **optional** price of each
run value group for every command price function. Failure must
also agree. A permutation of maximal runs implies this relation,
because the per-run prices are summed without a dependence on
order between runs. This equality transfers to the table search
and minimum header price.

The executable key sorts labels 16m+v, where v is a width from
0 through 15 and m is the number of additional occurrences in
the run. Division and remainder recover both values. Form runs
*after* concatenating the transmitted literal/length and distance
vectors, including any run crossing their boundary. This key
suffices for equivalence. Necessity for the entire price function
is not assumed.

The kernel checks three legal books. Two differ in the ordering
of their gaps and have the same key. A third has exactly the same
individual zero and two counts as the first, but their width-two
run charges are 24 and 9 at the specified test price. A histogram
of individual widths would conflate them.

## Partition and select

[DonorGrouping](../RCompress/Formats/Deflate/DonorGrouping.lean)
proves that a lowest body score per distinct key covers every
allowed donor by another of no greater combined price. Adding
the common class charge preserves this inequality. The result
spells the original token stream and is no larger than any
permitted competitor at the same bit position. The executable
memoizing variant returns the same representative as the
proof-oriented selector. Equal keys do not imply interchangeable
bits. Emit the actual winner in its own original width order.

With c candidates and at most r runs per key, build c keys and
run the full header pricing step once for each of u leaders,
where u ≤ c ≤ 569. Sorting a key by comparisons takes the usual
O(r log r) work. The pure list partition can inspect a quadratic
number of keys. It is a reference implementation. A future
implementation can store the winning body score and edit index
in a dictionary keyed by exact labels. Resolve collisions by full
equality, preserve the selected tie order and retain a direct
path when very few keys coincide. Cached keys occupy up to c
run vectors before deduplication.

## Checks and negative results

[DPartsStudy](../DPartsStudy.lean) checks the partition on 254
gap pairs summing to 253 and decodes each emitted header with a
nonempty trailing suffix. All 128 distinct classes agree with
the gap symmetry test. Repeated classes have different bits
despite matching costs. [DGroupStudy](../DGroupStudy.lean)
independently minimizes body scores with a hash map, checks the
minimum and re-reads the resulting block. On the dense example
569 edits reduced to 288 leaders. On the 14-edit example all
keys were distinct, leaving no savings in full price calls.
These are search counts only.

Replay the [complete permutations](Data/DParts.csv) and
[donor examples](Data/DGroups.csv) as follows. The workflow
also checks a [reduced subset](Data/DPartsQuick.csv) with
`--quick`.

```bash
set -eo pipefail
lake exe DPartsStudy | cmp - Research/Data/DParts.csv
lake exe DGroupStudy | cmp - Research/Data/DGroups.csv
```

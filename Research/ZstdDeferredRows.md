# Bound a live frontier by the exact pattern catalog

## A finite bound on the whole row

Let n be the number of remaining bytes, w a positive
direct width, H the compact position count and C(D)
the [exact number of possible offset patterns](ZstdDeferredCount.md)
at allowance D. Each row has at most

    H · C(D) · (n+1) · w

retained labels. [DeferredRows](../RCompress/Formats/Zstd/Reverse/DeferredRows.lean) derives this from the viable
suffix relation, the [packed representation](ZstdDeferredProjection.md)
and the direct scheduling profile bound. It applies
to a frontier, excluding upstream candidate lists,
the hash map, retained token paths and allocation
effects. The operational ring stores multiple rows.

## A reason to keep sparse representations

[UTableBoundStudy](../UTableBoundStudy.lean) varies allowance and width across four inputs.
The 16-byte binary case at width eight and allowance
sixteen reaches 395 labels at the root. The product
bound permits 3,812,526,080. These dimensions are
heavily correlated on actual inputs. Reproduce [UTableBound](Data/UTableBound.csv)
with `lake exe UTableBoundStudy | cmp - Research/Data/UTableBound.csv`.

The [56-bit minimum](ZstdDeferredMinimum.md) concerns
lossless reconstruction of the entire pending list.
For a planner whose only observation is the remaining
price, identifying states may offer another option.
Any such quotient must still account for the
[orientation counterexample](ZstdDeferredMinimum.md).

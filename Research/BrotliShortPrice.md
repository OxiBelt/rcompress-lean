# Two coordinates for an incomplete page

[ShortCharge](../RCompress/Formats/Brotli/Snapshots/Order/ShortCharge.lean) addresses the short final page failure from [the aligned study](BrotliOrderPhysicalWidth.md). Let w be the final width, P the sum of widths on preceding pages and S = P + w. If there are B pages the directory costs ceil(B times space(S) / 8) bytes. The payload is uP + ceil(tw/8). It is tempting to optimize S alone as for full pages.

For 0 ≤ t ≤ 8u the same payload equals ceil(((8u−t)P + tS)/8). Each coefficient is nonnegative. This gives a safe dominance test in (P,S) even when the directory size jumps by multiple bytes. For t = 8u the P term vanishes. At small t, a higher final width can pay for itself by making several prior pages narrower.

[MPPointStudy](../Experiments/MPPointStudy.lean) enumerates abstract point pairs with widths from zero through four. [MPPoint](Data/MPPoint.csv) counts strict reversals and dominance checks. A point pair need not be attainable by one actual row. Section 285 gives a physical witness. Reproduce with `lake exe TailGeometryStudy MPPoint | cmp - Research/Data/MPPoint.csv`.

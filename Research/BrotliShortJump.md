# A required directory jump for the third order

[HeaderCliff](../RCompress/Formats/Brotli/Snapshots/Order/HeaderCliff.lean) bounds the change of the directory when S increases by one. Its field width grows by at most one bit, and can grow only if the new total is a power of two. Hence a one-step rise costs at most ceil(B/8) bytes across B endpoints.

The interior point saves at least one byte against each extreme if the strict test fires. The two prior payload steps are equal, and twice the rounded middle tail charge is at least the right tail charge. Adding the two strict inequalities forces the directory rise on the right to be at least two. A common flat header charge would eliminate this effect entirely.

[MPCliffStudy](../Experiments/MPCliffStudy.lean) sets u = 2 and t = 4, then varies page count and hypothetical right prior within the width envelope. [MPCliff](Data/MPCliff.csv) is evidence about the guard. It does not establish a realizable ten-page witness. Reproduce with `lake exe TailGeometryStudy MPCliff | cmp - Research/Data/MPCliff.csv`.

# A conservation law for speculative gathering

[MaskTotals](../RCompress/Formats/Brotli/Snapshots/Order/MaskTotals.lean) prices q page masks and r range requests with q ≤ r ≤ 2q. Immediate collection costs r+2q, including a store per mask and a read back for pricing. Delayed collection costs r on a rejection and 2r+q on a pass. The paid-side saving of immediate collection is r−q. The speculative penalty on a rejection is 2q.

Summing gives the exact crossover under this model. The peak is measured in logical descriptor words including the terminal mask. The model excludes list metadata, arithmetic, allocator effects, common preparation of the solver bank and common optimizer work. It also assumes the immediate implementation stores and then reads each mask for its bound. Fusing that read into the producer would change the comparison.

[MTBoundStudy](../Experiments/MTBoundStudy.lean) checks the equation by incrementing counts per page. [MTBound](Data/MTBound.csv) keeps the five synthetic admission schedules distinct. Reproduce with `lake exe RootCostStudy MTBound | cmp - Research/Data/MTBound.csv`.

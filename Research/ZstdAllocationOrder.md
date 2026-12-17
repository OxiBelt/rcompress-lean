# Order sources by demand and offers by field width

[OfferOrder](../RCompress/Formats/Zstd/Catalogue/Allocation/OfferOrder.lean) uses a separate sort for each side of the assignment. Slot order is controlled by byte width alone. Only relative prices matter. Equal-cost offers can therefore be arranged without changing the optimum. The proof does not rely on a stable sort to identify a unique minimizer.

[NJOrderStudy](../Experiments/NJOrderStudy.lean) includes uniform demand, a heavy source, monotone frequencies and repeated counts. [NJOrder](Data/NJOrder.csv) records the observed tier populations. The generic sort provides a comparison baseline. With only four receiver widths, a future port can also partition offers by width. Reproduce with `lake exe AllocationCostStudy NJOrder | cmp - Research/Data/NJOrder.csv`.

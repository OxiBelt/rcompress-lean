# A two-source exchange with an exact saving

[PriceExchange](../RCompress/Formats/Zstd/Catalogue/Allocation/PriceExchange.lean) applies the classical rearrangement argument to a possible unused slot as well as ordinary swaps. For two occupied slots expand the old and new dot products and cancel common terms. If the cheaper slot is unused, no later price has to increase. The full-tail argument uses uniqueness so at most one later term changes.

[NJGainStudy](../Experiments/NJGainStudy.lean) enumerates the four possible Zstandard selector widths including zero, and all frequency pairs through 256 in order. [NJGain](Data/NJGain.csv) separates structural ties due to equal frequencies or equal prices from strict gains. The product is a byte count for this objective. It says nothing about the cost of moving catalogue entries. Reproduce with `lake exe AllocationCostStudy NJGain | cmp - Research/Data/NJGain.csv`.

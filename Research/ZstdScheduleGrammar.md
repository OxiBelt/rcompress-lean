# A fixed-block schedule independent of its solver

[FixedJobs](../RCompress/Formats/Zstd/Templates/Schedule/FixedJobs.lean) separates the block-price oracle from the scheduling algorithm. A job supplies a plain price P, a price R when reuse is free and a list A of allowed origins. A state is absent or contains one installed origin. Choosing plain costs P with no state change. Choosing a in A costs R plus H(a) unless the state already equals a, and sets the next state to a.

A mark stores the number of blocks following a coded choice and its origin. Plain actions write nothing. The inductive route also records the total price. It permits expensive choices and does not refer to the optimization recurrence. The later frame realization specializes P to the smaller of raw and RLE, and R to a complete paired block without a new book.

[KQModelStudy](../KQModelStudy.lean) records the activation prices in [KQModel](Data/KQModel.csv). Reproduce with `lake exe KQModelStudy | cmp - Research/Data/KQModel.csv`.

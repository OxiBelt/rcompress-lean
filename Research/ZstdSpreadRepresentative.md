# The minimum representative of a reservation class

[TailChoice](../RCompress/Formats/Zstd/Huffman/Reduction/TailChoice.lean) enumerates r+1 placements and minimizes by the exact emitted bit length. The arrangement proof means one placement is sufficient to dominate an arbitrary given tail. Taking the least price then dominates all tails in the class. Slot count is independent of the choice.

With two visible counts the twelve-slot cap leaves at most ten hidden positions. Keep any tied minimum, but preserve deterministic tie order if reproducible bytes matter. The theorem about mass four and three reservations is independent of the experiment.

[KOArrangeStudy](../KOArrangeStudy.lean) compares the chosen distribution against the shortest fee and slot count in [KOArrange](Data/KOArrange.csv). Reproduce with `lake exe KOArrangeStudy | cmp - Research/Data/KOArrange.csv`.

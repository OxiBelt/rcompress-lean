# Exhibit an unbounded additive history-write gap

[CompactGap](../RCompress/Algorithms/Reservation/CompactGap.lean) fills the ring with one delivery. This reaches the last scheduled capacity regardless of strategy. The second delivery is stable and the terminal marker incurs no transfer. Thus one opportunity can be made arbitrarily large even at fixed capacity.

The theorem `family` fixes the legal ten-bit window at 1,008 bytes and gives an accepted stream for each integer d ≥ 0. Its output length and original history requests are 2,016+d. The new history charge is 2,016. The unbounded gap concerns only the work of maintaining a ring after output already exists. Input reading, output production and pending storage still scale with the example.

[OCSharpStudy](../Experiments/OCSharpStudy.lean) checks arbitrary values of d up to 262,144 under the three policies in [OCSharp](Data/OCSharp.csv). This is a constructed witness. The [Canterbury data](ReservationEventCorpus.md) show no such overflow events on those protocols. Reproduce with `lake exe CompactCodecStudy OCSharp | cmp - Research/Data/OCSharp.csv`.

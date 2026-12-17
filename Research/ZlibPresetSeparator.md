# Every visible difference has a small witness

[HistorySeparation](../RCompress/Formats/Zlib/Preset/HistorySeparation.lean) chooses the side with a present byte. The single-copy step constructs a three-byte result there. The first-byte observation forces a contradiction if the same word produces the same result on the other history. The proof handles both invalidity and different successful results. It does not require a checksum.

The size bound comes from the threshold for that particular distance. There is no need to extend a word with dummy literals or to change the window. The test is available only if the output budget permits all three bytes.

[NADiffStudy](../Experiments/NADiffStudy.lean) places two different leading values before an identical suffix, then checks the suffix alone. [NADiff](Data/NADiff.csv) uses dot-separated decimal octets, in wire order. Reproduce with `lake exe PresetReachStudy NADiff | cmp - Research/Data/NADiff.csv`.

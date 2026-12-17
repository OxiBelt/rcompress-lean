# Reissue a validated formatted dictionary

[DictionaryAlias](../RCompress/Formats/Zstd/Catalogue/Relabel/DictionaryAlias.lean) decomposes an arbitrary formatted dictionary into the independent table-spelling and content relations. The fixed-width identifier changes neither total dictionary size nor any repeat bound. Reassembling gives exactly the original file with bytes four through seven replaced, in little-endian order. The new ID has to be nonzero. The unchecked byte operation alone does not validate an input or authorize an output.

[NIDictStudy](../Experiments/NIDictStudy.lean) checks named reassignment against the dictionary writer on data lengths through 128. [NIDict](Data/NIDict.csv) also covers the unchanged label. A zero label in a formatted dictionary fails the independent reader. Omission from a frame therefore requires a separate default selection. Reproduce with `lake exe RelabelSeriesStudy NIDict | cmp - Research/Data/NIDict.csv`.

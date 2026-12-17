# Find and emit the compulsory large-window reference

[PreparedOutputs](../RCompress/Formats/Shared/Search/PreparedOutputs.lean) uses semantic uniqueness of the three-byte word to force the writer to select the last ID for the distinguished file, independently of the direction policy. For the repeated file a constructive earlier candidate gives a size bound even without an exact uniqueness argument.

[LXResultsStudy](../Experiments/LXResultsStudy.lean) verifies exact payload bytes in [LXResults](Data/LXResults.csv). The repeated, distinguished, mapped and promoted variants choose IDs 32767, 534773759, 534773759 and 8355839 respectively. The shared representation describes a large logical address space with repeated bindings. A prepared index can still duplicate construction work across those bindings, which motivates the next optimization. Reproduce with `lake exe BrotliLengthsStudy LXResults | cmp - Research/Data/LXResults.csv`.

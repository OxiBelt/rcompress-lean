# Transfer the physical wire theorem to a shared encoder

[PreparedRefinement](../RCompress/Formats/Shared/Search/Share/PreparedRefinement.lean) reuses the original file-level domain theorem by rewriting the entire parsed index. The oracle comparison uses actual lengths after packing. The proof quantifies over arbitrary policies, including those selected using workload data.

[LYBookStudy](../Experiments/LYBookStudy.lean) checks a three-byte spelling of a zero LZ prefix, a present 64-entry context map and four affix variants of ShiftAll in [LYBook](Data/LYBook.csv). The negative trailing-byte test concerns an entire serialized dictionary consumed by the whole-file entry point. Reproduce with `lake exe BrotliSharingStudy LYBook | cmp - Research/Data/LYBook.csv`.

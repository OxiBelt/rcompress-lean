# A vector of 241 independent minimum witnesses

[GlobalMinima](../RCompress/Formats/Zstd/Huffman/Reduction/GlobalMinima.lean) starts with one absent best entry for every origin. For each candidate, zip its price row with the current best vector using the stable improvement operation. Equal row sizes matter because a generic zip silently discards a longer suffix.

For M methods, this compares 241M optional offers with 241 best entries and one candidate row logically needed at a time. The executable model uses lists and a right fold. A port may stream the method identifiers in reverse and keep a fixed winner array. This bound excludes the resident method catalogue and table setup.

[KOAnswerStudy](../KOAnswerStudy.lean) checks emitted bytes and support at four slot limits in [KOAnswer](Data/KOAnswer.csv). Reproduce with `lake exe KOAnswerStudy | cmp - Research/Data/KOAnswer.csv`.

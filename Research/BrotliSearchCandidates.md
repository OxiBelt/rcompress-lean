# At most 28 relevant IDs per initial output

[CompiledQuery](../RCompress/Formats/Shared/Search/CompiledQuery.lean) obtains the order for initial context zero from the actual compiled file. The valid-file theorem supplies the ordered sources and their well-formedness. Searching each length filters away empty results and retains the earliest ID for every successful length.

The fixture in [LXQualify](Data/LXQualify.csv) from [LXQualifyStudy](../Experiments/LXQualifyStudy.lean) stores two words at every length and supplies leading affixes of up to 27 repeated bytes. A 31-byte run of 65 can use any of the 28 base lengths. The candidate list is sharp for the stated one-per-length policy. It does not imply that every candidate survives further price comparisons. Reproduce with `lake exe BrotliLengthsStudy LXQualify | cmp - Research/Data/LXQualify.csv`.

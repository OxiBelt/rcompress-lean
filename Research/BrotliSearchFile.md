# A byte-level entry point for prepared static encoding

[DictionaryEncoder](../RCompress/Formats/Shared/Search/DictionaryEncoder.lean) checks the output extent before building the directory. Valid words can contribute at most 31 base bytes and 510 affix bytes. The interface also exposes readIndex so repeated queries can reuse the parse and prepared data. File determinism transfers the minimum theorem to all admitted interpretations of the same bytes.

The fixture puts 255 bytes on each side of a 31-byte word. [LXFilesStudy](../Experiments/LXFilesStudy.lean) compares staged and one-shot encoding and includes truncation, trailing dictionary bytes, empty and excessive output, a missing byte and reversal in [LXFiles](Data/LXFiles.csv). A general encoder needs a separate fallback for a target outside this single-reference domain. Reproduce with `lake exe BrotliLengthsStudy LXFiles | cmp - Research/Data/LXFiles.csv`.

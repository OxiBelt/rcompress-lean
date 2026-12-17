# One complete tokenization for many presets

[ParsedTask](../RCompress/Formats/Zlib/Preset/ParsedTask.lean) addresses the denied preflight branch of the catalogue reader. Its input is the complete post-ID remainder. Reserve four bytes for the trailer and apply the exact token reader to the remaining prefix. Neither a preset nor the output is needed for this step. Misplaced whole trailing bytes fail the raw exact-consumption rule.

No assumption that the output checksum is correct enters this structural result. Only a successful interpretation of the token list can make that claim. The implementation retains the token list. A deployment using a bounded block buffer needs independent handling of very long token streams.

[NDTaskStudy](../Experiments/NDTaskStudy.lean) covers stored, fixed and dynamic words, proper and shortened trailers, added octets and empty input. Structural parse and later data validity are separated in [NDTask](Data/NDTask.csv). Reproduce with `lake exe ProjectTraceStudy NDTask | cmp - Research/Data/NDTask.csv`.

# An input and output budget for the full raw language

[ShortStreams](../RCompress/Formats/Zlib/Preset/ShortStreams.lean) distinguishes consumed raw bytes from all bytes presented to a suffix reader. Within the language relation the input bound applies only to the consumed word. For the direct equality of two suffix readers it applies to the complete supplied slice. A caller with a longer unbounded suffix needs a separate bound on the consumed field.

Induction over the independent bitstream threads identical prior output and cannot increase the available wire budget. Below three output bytes no legal copy can appear, even with arbitrary compressed input. Both statements apply to raw DEFLATE. A zlib FDICT check must still cover the full original preset.

[NARawStudy](../Experiments/NARawStudy.lean) exhausts input words through two bytes and includes deterministic longer prefixes, complete probes, truncated probes and borrowed suffixes. [NARaw](Data/NARaw.csv) records actual successful and unsuccessful reads. Reproduce with `lake exe PresetReachStudy NARaw | cmp - Research/Data/NARaw.csv`.

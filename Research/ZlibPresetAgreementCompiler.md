# Compiling a group to one bounded sample

[ConsensusScope](../RCompress/Formats/Zlib/Preset/ConsensusScope.lean) freezes the first item once, then compares each next image subject to the current code. It does not retain a matrix or the remaining histories in its output. Each complete checksum still costs a scan of the supplied dictionary. Additional suffix comparisons are capped by a nonincreasing history threshold. The caller can reuse this result across messages.

This representation suffices for the universal agreement decision. A caller resolving a message on which universal agreement fails must keep or reacquire the original catalogue, or use a separately verified per-message index. The one representative alone does not carry all possible distinct outputs.

[NBPolicyStudy](../Experiments/NBPolicyStudy.lean) covers small and maximum suffixes and compares the entire output cache with the reference in [NBPolicy](Data/NBPolicy.csv). Reproduce with `lake exe PresetGroupStudy NBPolicy | cmp - Research/Data/NBPolicy.csv`.

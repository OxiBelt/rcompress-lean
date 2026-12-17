# Carry both resource limits across the conversion

[ConvertedCost](../RCompress/Formats/Container/Profiles/ConvertedCost.lean) uses the exact bounded extraction theorem. No positioned chunk is modified and the framing profile changes only its interpretation of the flipped bit. The output ledger, reference resolutions and maximum chunk extent therefore agree. The invoice proof is independent of the input partitions.

[NKCapStudy](../Experiments/NKCapStudy.lean) contrasts two-piece input plus an empty packet with a one-byte-at-a-time converted stream. [NKCap](Data/NKCap.csv) crosses the required grant and peak chunk size independently. The cap is a per-chunk encoded payload limit. It does not bound the entire decoded bank or the retained directory information. Reproduce with `lake exe ProfileConversionStudy NKCap | cmp - Research/Data/NKCap.csv`.

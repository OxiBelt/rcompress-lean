# Reassembling starts from an exclusive scan

[WholeWordFlags](../RCompress/Formats/Brotli/Segmentation/WholeWordFlags.lean) classifies complete quartets independently. Project a transition for the requested operation, perform an exclusive scan under composition, then zip the incoming states with the records. Selecting one four-bit row per record yields all starts. The proof first connects this assembly to the serial carry interpreter using the flag concatenation law. Parallel carry agreement and the padding lemma finish the proof for arbitrary input lengths.

Classification and transition formation can overlap across quartets. The row selection must use the incoming state for the same record. An inclusive scan would select a row for the next quartet. Store the records in source order and trim the result before interpreting starts as owners.

[MGCarriesStudy](../Experiments/MGCarriesStudy.lean) compares both arrays for 128 inputs per length and legal incoming state. The starts column in [MGCarries](Data/MGCarries.csv) counts scalar leaders once per input. Reproduce with `lake exe BrotliSnapshotsStudy MGCarries | cmp - Research/Data/MGCarries.csv`.

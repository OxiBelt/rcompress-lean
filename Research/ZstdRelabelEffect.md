# Compare two dictionary effects

[SourceEffect](../RCompress/Formats/Zstd/Catalogue/Relabel/SourceEffect.lean) compares the repeat tuple, optional Huffman alphabet widths and depth, all three optional sequence tables, and chronological content. It deliberately leaves the numeric ID out of this tuple because the two policies have already selected their sources by their own authorization rules. It ignores proof objects that certify the same Huffman data.

This test is sufficient for any unchanged block sequence. Some specific bodies can be insensitive to unequal tracks or unused content. The current test declines these substitutions. Comparing full sources can be expensive. Validate each distinct source pair outside an inner frame loop when the manifest is immutable.

[NISourceStudy](../Experiments/NISourceStudy.lean) compares alternative formatted spellings, new repeat states, reversed content and raw data in [NISource](Data/NISource.csv). Checking only content would permit replacing a table-bearing source with an uninitialized one. Reproduce with `lake exe RelabelHeaderStudy NISource | cmp - Research/Data/NISource.csv`.

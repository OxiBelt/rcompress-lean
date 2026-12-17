# Ordinary and Shared decoding with packed row choices

[PaletteStream](../RCompress/Formats/Brotli/Snapshots/PaletteStream.lean) preserves context promotion by proving the projected sources still have the original dictionary order. Missing choices and invalid promoted indices return failure. The resolver satisfies the static lookup contract for the exact source environment. Full agreement then uses that contract through the initialized window and block reader.

This first installation creates one bank per logical binding. The later pooled implementation removes those repeated allocations. Both depend on the source bytes remaining immutable while the metadata is live. The result is stated against the existing modeled grammar and its declared interpretation choices.

[MKDecodeStudy](../Experiments/MKDecodeStudy.lean) checks an ordinary dictionary, one custom Shift group and a file addressing the 64th binding. It changes both layout and capacity. Acceptance of a modified stream in [MKDecode](Data/MKDecode.csv) is compared with the baseline and does not assert recovery of the previous output. Reproduce with `lake exe PaletteLayoutsStudy MKDecode | cmp - Research/Data/MKDecode.csv`.

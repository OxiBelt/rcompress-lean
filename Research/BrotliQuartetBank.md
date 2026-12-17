# A capped mask bank for one length

[PreparedEngines](../RCompress/Formats/Brotli/Segmentation/PreparedEngines.lean) stores a prefix of each base-word row in an array of UInt64. For a nonempty row, divide the dictionary ordinal by the row population to select the transform and take the remainder to select the word. Fetch bytes from the original source. On a whole-word hit attach its stored flags, and on a miss compute the same pair from the fetched bytes. First-only and other actions skip this read.

Zero population and a missing transform return failure before any edit. A missing mask is a recoverable cache miss. Substituting an all-zero mask would lose starts. The array stores no duplicated payload and supports arbitrary rank reuse, including distinct parameters applied to the same source.

[MGDispatchStudy](../Experiments/MGDispatchStudy.lean) probes row starts, limits, last entries and invalid ranks in [MGDispatch](Data/MGDispatch.csv). The covered column counts successful addresses under the cap. It includes transforms that bypass the mask, so it is an upper bound on actual mask loads in these probes. Reproduce with `lake exe BrotliSnapshotsStudy MGDispatch | cmp - Research/Data/MGDispatch.csv`.

# Route any verified transform engine through dictionary lookup

[DictionaryLanes](../RCompress/Formats/Brotli/Segmentation/DictionaryLanes.lean) preserves identity, omission and affix behavior. The only replaceable component is execution of the first or all requested groups. A successful reference uses the same word slice and transform rank as before. Failure at an absent depth or rank is preserved as well.

[MDApplyStudy](../Experiments/MDApplyStudy.lean) covers the complete built-in address population across lengths four through 31. The resulting 17,661,472 logical output bytes include all repeated and affixed values. No claim is made that a particular compressor emits all those references. Reproduce with `lake exe BrotliLanesStudy MDApply | cmp - Research/Data/MDApply.csv`.

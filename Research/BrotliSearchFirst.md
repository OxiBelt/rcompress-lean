# Stop at the first matching dictionary

[EarliestBinding](../RCompress/Formats/Shared/Search/EarliestBinding.lean) uses an interface storing a segment's full logical size and a local lookup. The relation Static splits into a local hit or a later hit with the first capacity added back. Even an empty segment participates in this rule with a zero offset.

Only evaluate the tail on a local miss. The numerical offset uses the original capacity, regardless of any compression of the index or removal of duplicate keys. [LXChoiceStudy](../Experiments/LXChoiceStudy.lean) includes repeated target bytes and empty segments in [LXChoice](Data/LXChoice.csv). Reproduce with `lake exe BrotliLengthsStudy LXChoice | cmp - Research/Data/LXChoice.csv`.

# A price set in fixed-width words

[GrowthWords](../RCompress/Algorithms/Reservation/GrowthWords.lean) stores UInt64 words. Reads beyond the allocated prefix return zero. Writing word q replaces it if present and otherwise appends precisely enough zero words before pushing the new value. The size becomes max(old size,q+1). In the intended use insertion prices strictly increase, so only the last existing word or a newly allocated word can change.

[NPWordStudy](../Experiments/NPWordStudy.lean) exercises 248 overwrites and fills a total of 34,844 gap words in [NPWord](Data/NPWord.csv). These are logical word counts. A unique owner can reserve capacity to avoid physical copies of earlier words. An implementation with sharing needs to charge any actual copying separately. Reproduce with `lake exe GrowthMarksStudy NPWord | cmp - Research/Data/NPWord.csv`.

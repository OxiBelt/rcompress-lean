# Request the missing original phase directly

[OriginRequest](../RCompress/Formats/Shared/Search/OriginRequest.lean) normalizes the desired core once for the class. For target phase y, period M and signed displacement d, request the same normalized bytes and phase (y+M−(d mod M)) mod M. A matching normalized string ensures the source has the same period. The resulting phase can be used as a lookup key even when the inverse would have no single legal parameter.

For fixed operations project the word through the action at construction and store phase zero. This includes many-to-one omissions and Ferment. The target is already in projected space. [LWReverseStudy](../Experiments/LWReverseStudy.lean) checks the four-byte signed corner case explicitly in [LWReverse](Data/LWReverse.csv). Reproduce with `lake exe BrotliSearchStudy LWReverse | cmp - Research/Data/LWReverse.csv`.

# Factor scheduling choices by shared coding fee

Two equal-length matches can have identical coding fees and
different effects on an execution schedule. [LearnedRepeatFees](../RCompress/Formats/Deflate/Learned/LearnedRepeatFees.lean) separates a
price key from the original token. The key for a copy consists of
its length and the distance **symbol**. The price includes the
width of the extra field but is independent of its value.
A literal uses a different key variant.

Each of the thirty possible distance symbols supplies at most
one key per fixed length. This bound concerns distinct lookups.
Different keys can still yield equal numeric charges, and a
particular book may enable fewer symbols. It would be unsound
to replace the actual distances in the decoded stream by these
price keys.

[JShareFeeStudy](../JShareFeeStudy.lean) crosses four books, seven lengths and three distance
sets. Reproduce [JShareFee](Data/JShareFee.csv) with `lake exe JShareFeeStudy | cmp - Research/Data/JShareFee.csv`. The reference list collector
preserves one occurrence of each key. Its linear membership
checks should be included when pricing this prototype.

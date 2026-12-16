# Invert decoding by appending one end byte

Append one byte with an end marker in the low half to any
payload candidate. [NibbleSuffix](../RCompress/Formats/Deflate/Coupled/NibbleSuffix.lean) proves the resulting byte sequence
starts with a complete grammar spelling. It may have ended
before that extra byte.

Suppose the general stream reader already succeeded on the
original input. Its stream proof also works after extension
with the old suffix followed by the artificial marker. The
constructed spelling and this old proof can be read at the
larger of their output lengths. Determinism identifies the
outputs and the two suffixes. Right cancellation removes the
artificial byte, proving the required spelling of an original
input prefix.

This is a proof device. A production reader must never complete
truncated input by manufacturing an end marker. [KNSuffixStudy](../KNSuffixStudy.lean) tests
both sides in [KNSuffix](Data/KNSuffix.csv), including two untouched follower bytes. Reproduce with `lake exe KNSuffixStudy | cmp - Research/Data/KNSuffix.csv`.

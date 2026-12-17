# A direct flag and byte delimiter

[TaggedBytes](../RCompress/Algorithms/Checkpoint/Variable/TaggedBytes.lean) uses a clear flag for a full payload. For a shorter length, set the flag, prefix the data with one byte of value 1 and pad on the left with zeros to the required size. The decoder removes leading zeros and exactly one delimiter. An all-zero flagged payload represents absence. Data bytes equal to the delimiter, including leading ones, are never ambiguous.

[NGFastStudy](../Experiments/NGFastStudy.lean) includes full, near-full, short and empty bodies in [NGFast](Data/NGFast.csv). Both marking and removal can traverse the whole field. They avoid arithmetic on a single integer as wide as the payload. The delimiter inverse is specified for generated representations. Canonical recognition is a separate step. Reproduce with `lake exe VariableBytesStudy NGFast | cmp - Research/Data/NGFast.csv`.

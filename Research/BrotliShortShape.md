# An exact split for arbitrary row lengths

[PartialRow](../RCompress/Formats/Brotli/Snapshots/Order/PartialRow.lean) computes the count B by the existing integer page formula and uses the same array to extract the first B−1 chunks and the final chunk. With a nonempty multiple of the page size, the last chunk is full. For an empty row the count is zero and natural subtraction selects an empty terminal sentinel at index zero.

Every subpage inherits the original ordinal bound. The earlier-group length is B−1, and any row with at most 32,768 labels has B ≤ 4,096. These facts make the packed guard straightforward. A zero unit is reserved for the separate unpaged representation.

[MPVectorStudy](../Experiments/MPVectorStudy.lean) compares concatenation with the entire input and compares the lists of nonempty chunks with the original splitter in [MPVector](Data/MPVector.csv). An empty sentinel adds one logical group to the family and zero physical fields. Reproduce with `lake exe TailSearchStudy MPVector | cmp - Research/Data/MPVector.csv`.

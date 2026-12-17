# Price a DEFLATE transfer without materializing alternate output

[TokenInvoice](../RCompress/Algorithms/Reservation/TokenInvoice.lean) stores emitted length, capacity before the group and capacity after it. The full and shortened charges follow directly. The independent projection computes the output length from literal and match sizes. It evaluates the given plan at the old and new logical positions, each clipped to the horizon.

The theorem requires a successful expansion. Token sizes by themselves cannot establish history availability, syntactic legality or sufficient credit. [ODBatchStudy](../Experiments/ODBatchStudy.lean) checks fully repeated distance-one matches and includes the empty-history refusal in [ODBatch](Data/ODBatch.csv). Reproduce with `lake exe CompactSurveyStudy ODBatch | cmp - Research/Data/ODBatch.csv`.

# A combined endpoint and representative table

[CombinedEndpoints](../RCompress/Formats/Brotli/Snapshots/Pages/CombinedEndpoints.lean) represents labels by a single narrow vector or by cumulative page fields. Optional lookup returns a label only for a live position. That label addresses the row's common packed mask table. The support invariant ensures every legal label has exactly one associated value. The proof does not require a 16-bit absolute byte position.

At 32 entries per page, the frequency order used 231 endpoint bytes plus 884 ordinal bytes and 291 representative bytes on the standard data. The smallest fixed size with the earlier three-byte directory had used 2,063 in total. Directory access is an extra dependency relative to an unpaged row.

[MLScalarStudy](../Experiments/MLScalarStudy.lean) executes nine period choices and three label orders per length. It compares every recovered stamp and candidate cost in [MLScalar](Data/MLScalar.csv). The zero period encodes the no-directory option. Reproduce with `lake exe LabelLookupStudy MLScalar | cmp - Research/Data/MLScalar.csv`.

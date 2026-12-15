# Exactly 57 bits for a pending varint

The [packet scanner](ContainerVarintReader.md)
can stop on any sequence of at most eight continuation
bytes. Let k be the length of that sequence and d its
accumulated value without the continuation marks.
Then 0 ≤ d < 128^k. A continuation consisting of
the terminating digit one returns

    128^k + d.

The resulting intervals for different k are
disjoint. At fixed k the original digits are
recoverable by repeated division and remainder.
The tempting terminating zero does not separate
prefixes of different lengths. In particular,
the empty prefix and the prefix 0x80 both give
zero with that ending. Digit one distinguishes
them.

## Dense and sparse encodings

[VarintMinimum](../RCompress/Formats/Container/VarintMinimum.lean) constructs a dense bijection by ranking
the empty string first and combining one of 128
digits with the rank of the rest. The number of
indices is the sum of 128^k for k from zero to
eight, exactly 72,624,976,668,147,841. A code
that reproduces only the numeric result on all
tails must already be injective on this family.
The converse follows from recovering the prefix
and invoking the original reader.

This count exceeds 2^56 but fits 2^57. The value
of the distinguishing experiment itself also fits
57 bits and makes a useful sparse alternative.
It avoids a length lookup at the expense of unused
patterns. The bound excludes terminal status, other
parser fields and restoration costs.

## Checks

[VWidthStudy](../VWidthStudy.lean) runs all indices through two pending bytes
and deterministic samples for each larger size.
All 41,137 rank, inverse and observation checks pass.
The zero index and index 2^56 also show why simply
truncating the dense code is unsafe. Replay [VWidth](Data/VWidth.csv)
with `lake exe VWidthStudy | cmp - Research/Data/VWidth.csv`.

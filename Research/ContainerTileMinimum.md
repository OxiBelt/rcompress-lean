# Exact checkpoint capacity at zero output

A zero decoded-byte budget alone cannot bound the memory
needed to remember prior directory obligations. Use the
[separating layouts](ContainerTileSeparation.md) with a
fixed policy, a standard Brotli table and an empty machine.

[TileMinimum](../RCompress/Formats/Container/TileMinimum.lean) shows that padding, the selected empty raw resources,
a directory and a footer preserve a clean machine and
leave zero credit unchanged. The matching appendix
therefore succeeds through execution. The independent
inspection theorem rejects every mismatching appendix at
the same extent. A visible empty resource is still a
resource even though its byte volume is zero.

## Exact information requirement

`Sufficient` quantifies over checkpoint and continuation
functions. A checkpoint must recover **acceptance on
every suffix**. An encoder assigning the same code to
two different words would give the same answer on the
first word's appendix, contradicting separation.
Conversely an exact [rank](ContainerTileCounting.md)
can recover the prefix and call the original acceptor.
For n satisfying the two `Room` bounds, `minimum`
therefore characterizes feasible capacities by
A(n) ≤ capacity. Any general byte-prefix scheme
specializes to this family, so a w-bit code must
satisfy A(n) ≤ 2^w.

The upper bound uses arbitrary computation. It can
restore the full prefix and makes no claim to bound
temporary working storage. The lower bound even grants
the extent externally and asks only for the decision.
Retaining output elsewhere and reading it back would
be additional accessible state. A future implementation
can instead limit queued headers, require a seekable
source or use exact rank checkpoints for the subfamily.

## Replay

[TZeroStudy](../TZeroStudy.lean) covers all pairs through twelve tile bytes and
selected ranks up to 64. Of 14,797 comparisons, 736
accept. Every accepted two-packet extraction produces
zero payload volume with zero remaining credit. The
negative cases exercise actual acceptance, including
changes of header visibility.

Replay [TZero](Data/TZero.csv) with `lake exe TZeroStudy | cmp - Research/Data/TZero.csv`.

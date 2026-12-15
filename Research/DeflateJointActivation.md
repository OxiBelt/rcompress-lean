# One descending sweep of match lengths

## A changing active set

Use the [endpoint index](DeflateJointEdgeScan.md) with the
[price array](DeflateJointBuckets.md). Visit lengths from the
largest upper endpoint down through three. At each length n,
insert all distances at that endpoint into the existing bank,
then emit one length-n copy for every occupied cell. No entry
expires before the end because every legal length interval
starts at three. The implementation keeps tokens as witnesses
and does not need the mathematical list of active distances.

[JointActivation](../RCompress/Formats/Deflate/JointActivation.lean) uses a separate sequence of activation lists in the proof.
`bank` equates the bank after any number of steps with a direct
construction on the accumulated list. `eligible` identifies
that list by upper endpoints. `copies_iff` relates the complete
output to each per-length group. The emitted order follows
the implementation's choice to prepend each shorter group.
No cross-length comparison is needed.

## Evidence

[FActiveStudy](../FActiveStudy.lean) tests both the intermediate banks and the emitted
selections against independent reconstruction on synthetic
spans. It includes an empty range and the full 258-byte
ceiling. On 80 settings, the descending scan makes 9,216
distance updates versus 259,416 repeated offers for rebuilding
each active set. The number of emitted copy tokens is 11,586.
Reproduce [FActive](Data/FActive.csv) with `lake exe FActiveStudy | cmp - Research/Data/FActive.csv`. Initializing the array and scanning
its cells still cost work. Total execution cannot be inferred
from the number of updates alone.

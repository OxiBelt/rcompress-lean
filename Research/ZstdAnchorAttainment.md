# Certify a globally optimal offset trace in one scan

## A certificate with a converse

Update one three-distance anchor for each request using
its actual distance. Flag a zero-literal request for the
current first distance when the second slot is different.
If the scan is clear, the local predicted values realize
the requests and minimize the predefined offset tariff,
including its terminal exception.

[AnchorAttainment](../RCompress/Formats/Zstd/Reverse/AnchorAttainment.lean) proves necessity as well. Every suffix is bounded
from below by the prediction for the advanced anchor.
Equality of the entire cost forces equality at the head
and in the suffix. The [one-step theorem](ZstdAnchorTight.md)
then forces exactly the next anchor, propagating the
induction even when several values have the same cost.
On failure increase the lower bound by one bit.

## Evidence and handoff

[YCleanStudy](../YCleanStudy.lean) exhausts up to four requests over four distances,
two literal counts and five initial states, including
duplicate slots. Of 23,405 inputs, 15,113 certify. Among
the 8,292 failures, 858 miss by exactly one bit.
Reproduce [YClean](Data/YClean.csv) with `lake exe YCleanStudy | cmp - Research/Data/YClean.csv`.

The decision pass is linear in commands with three
distance registers and constant extra state. This Lean
prototype materializes a predicted list on success.
A future implementation can keep a provisional log or
recompute after the pass. For a required terminal state
also compare the final anchor. The result is a free-end
minimum, and a specified different endpoint may require
more work. Bit and byte optimality are distinct near a
rounding boundary.

# Exact dominance above a sharp saturation threshold

## Necessity with a single revealing occupancy

Once the cap reaches 2w−2, every steady capacity equals w.
For a proposed replacement with smaller first capacity than
the incumbent D, set the incoming occupancy to D−1. It is
positive because the replacement has a positive, strictly
smaller capacity. The incumbent admits one free byte. The
replacement must start a fresh wave. At length one this
increases charge immediately. At greater length it amounts
to one more step on a charged uniform run, which strictly
worsens the lexicographic carry. Sufficiency follows from
[the two capacity tests](DirectGraphEnvelope.md).

[JointSaturation](../RCompress/Formats/Deflate/JointSaturation.lean) proves both directions for all positive lengths. The
fixed price version additionally compares the distance
extra-bit counts. For history c ≥ w, the general **scheduling**
threshold is also necessary. If c < 2w−2 choose distance
w−1 against distance one and match length w. Starting from
closed occupancy, the larger distance cannot grow to a
second whole period, while the unit distance reaches w.
This proof concerns the abstract scheduling order. It does
not claim every particular filtered input needs this much history.

## Evidence

[FSatStudy](../FSatStudy.lean) compares clipped order with the exact two-sample
test, with and without actual fixed-price comparisons.
Of 211,038 cases, all 152,952 at saturation agree. Outside
that region there are 3,371 mismatches of scheduling order
and the simplified joint test would accept 370 unsupported
directions while missing 841 safe ones. Reproduce [FSat](Data/FSat.csv)
with `lake exe FSatStudy | cmp - Research/Data/FSat.csv`. Use the exact general test when the guard fails.

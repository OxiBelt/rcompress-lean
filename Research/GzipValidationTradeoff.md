# Exact loss along an improving probe trace

For a fixed legal extra region x and a correct
deterministic reader, consider the other legal
regions of the **same length** on which the reader
returns the same answer and probe sequence. Measure
loss against the three-probe jump reader on each
of those alternatives. Require a strict saving on x.

## Lower bound

The [landing proof](GzipValidationLandings.md)
gives 765 internal positions when a high byte is
left out. Substitution into the [decision-tree
comparison](GzipValidationCharge.md) gives at least
764 excess probes on a legal alternative with the
same trace. The proof uses deterministic observation
stability. The lower bound does not assume any
specific order of the requests.

## Matching family

[ValidationTradeoff](../RCompress/Formats/Gzip/ValidationTradeoff.lean) takes a first record with low length l and
a chain of 255 records of width 256. Each has a
252-byte payload. Varying the high byte h of the
first length absorbs h whole records into its payload
and leaves 255−h records. The region size is
65,284+l for 0 ≤ l ≤ 251. The baseline pays 3(256−h).

Probe the second identifier and low length of the
first record, then all three validation fields at
each of the 255 chain positions. These 767 positions
force acceptance on a match regardless of h. Use the
ordinary reader as fallback on any disagreement.
At h = 0 the saving is one. At h = 255 the loss
is 764. Every other legal input of this length has
at least one record, so any alternative sharing
that trace loses at most 764. The theorem `exact`
therefore characterizes the minimum achievable loss
on the trace at every such region length.

## Rejected extrapolation

This is not a guarantee on all branches. [GFanStudy](../GFanStudy.lean)
checks 252 lengths times 256 initial high bytes.
Each length gives one saving, zero ties and 255
losses. Changing the final queried high byte in
the payload of the h = 255 case still leaves a
valid single record. The specialized path now
performs 767 probes followed by three repeated or
new baseline reads. The overall loss rises to 767.
A fallback should reuse already available answers.

Replay [GFan](Data/GFan.csv) with `lake exe GFanStudy | cmp - Research/Data/GFan.csv`.

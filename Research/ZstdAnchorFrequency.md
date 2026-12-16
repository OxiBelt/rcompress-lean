# Count the request lists that certify

## One exclusion per step

Under the stated initial conditions the anchor's first
two slots stay different. Every request moves its
distance into the first slot. Thus at every step the
[scan](ZstdAnchorAttainment.md) excludes exactly one
pair from the 2D possibilities, the previous distance
with zero literals. Choices may depend on the history
while their number stays fixed.

[AnchorFrequency](../RCompress/Formats/Zstd/Reverse/AnchorFrequency.lean) constructs the lists, proves exact membership
and absence of duplicates, and computes their count
as (2D−1)^n. Use a positive distance alphabet to
interpret every accepted word as an attained offset
minimum. The count ignores byte history legality. It
is neither a corpus frequency nor a probability model
for actual compressed data.

[YFreqStudy](../YFreqStudy.lean) compares direct generation and a filter over
the full product for D from one through six and n up
to four. With six distances, 14,641 of 20,736 words
of length four pass. Reproduce [YFreq](Data/YFreq.csv) with `lake exe YFreqStudy | cmp - Research/Data/YFreq.csv`.
For a future encoder, exploit the adjacency test on
an actual parse before considering generic word counts.

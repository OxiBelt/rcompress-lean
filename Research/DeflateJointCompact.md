# Compact emission with unchanged activations

## Preserve the bank

Run the original [descending sweep](DeflateJointActivation.md)
with one change. Before mapping the active bank to output
copy tokens, apply the [boundary overlap test](DeflateJointOverlap.md).
Do not update the bank with that filtered view. `bank` in
[JointCompact](../RCompress/Formats/Deflate/JointCompact.lean) proves equality of the persistent state, while
`shorter` proves a sublist relation on its accumulated output.
Therefore all previous legality and size bounds still hold.

Coverage uses the bank at the exact moment when the original
length was visited. The active-set proof identifies the
competitor's distance, and the trimmed array supplies its
replacement. The saturated transfer comparison then supplies
the required coding and scheduling substitution. This method
does not excuse a small cap that fails the saturation test.

## Controls

[FCompactStudy](../FCompactStudy.lean) holds the reference successor table fixed over 70
graphs. The compact method removes at least one candidate
in 18 cases. The aggregate edge count falls from 60,152
to 56,142 and the corresponding extension opportunities
fall from 122,418 to 116,204. All original admitted edges
still have a certified substitute. Reproduce [FCompact](Data/FCompact.csv) with
`lake exe FCompactStudy | cmp - Research/Data/FCompact.csv`. The extra comparison can outweigh the avoided
extensions on sparse data. Keep the original array and
pairwise alternatives available for workload evaluation.

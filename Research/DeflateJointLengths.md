# Disjoint comparison groups by match length

## Grouping before pruning

Given a decidable preorder, a Boolean classifier that agrees
on any comparable pair commutes with the [pruning fold](WavePreorderPruning.md).
In the insertion step an early exit and an old-element deletion
both involve a comparable pair. An incomparable element is
retained independently of any decision on the remaining list.
This establishes the insertion identity, then the fold identity.

[JointLengths](../RCompress/Formats/Deflate/JointLengths.lean) instantiates the condition with a fixed match length.
A [replacement](DirectMatchOrder.md) must consume the same
number of bytes and nontrivial replacements are between copies.
The returned distance list including tie representatives
is therefore unchanged when the input is filtered to that
length first. An implementation can group once by active
length. Repeatedly traversing the full input to select each
length is only a reference method.

## Controls

[FLengthStudy](../FLengthStudy.lean) compares 2,904 groups of lengths three through 24,
with 51,920 initial and 6,764 retained matches. The maximum
group size after pruning is six. In 206 unsaturated groups
a price class contains more than one surviving distance.
None at the [sufficient ceiling](DeflateJointPruning.md)
has this property. Reproduce [FLength](Data/FLength.csv) with `lake exe FLengthStudy | cmp - Research/Data/FLength.csv`. These
repetitive examples expose why the one-per-price rule
must be guarded.

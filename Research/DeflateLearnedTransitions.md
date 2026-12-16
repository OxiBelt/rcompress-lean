# Find the first width needing 27 slots

[LearnedTransitions](../RCompress/Formats/Deflate/Learned/LearnedTransitions.lean) transfers monotonicity from the number of admitted starts
to the slot bound. Evaluate the bound at widths 8,193 and
8,194. Together these two checks and the
[matching lower construction](DeflateLearnedEnvelope.md)
settle the first occurrence of the maximum.

[JTransitionStudy](../JTransitionStudy.lean) reports the first and last width in each regime and
checks the threshold at every integer. Reproduce [JTransition](Data/JTransition.csv) with
`lake exe JTransitionStudy | cmp - Research/Data/JTransition.csv`. The large values of w test the mathematics of direct
lane groups. They do not describe the width of a particular
instruction set.

A smaller fixed allocation is justified when the application
restricts widths in advance. The fast comparison still requires
capacity at least 2w−2.

# Exact read counts along a legal path

[PrefixWork](../RCompress/Formats/Brotli/Snapshots/PrefixWork.lean) indexes the selected child from zero. At position j among d children, ranking sums exactly j preceding weights. A direct inverse would inspect j+1. The deferred inverse uses min(j+1,d−1). The proof follows lower endpoints through the recursion and identifies the instrumented total with the sum of those local charges.

The executable reference classifies the byte before ranking, computes transitions and builds flags after unranking. None of those operations are counted as weight reads. The saving of 305,051 reads on the enumerated corpus is a property of this one cost projection.

[MJLeanStudy](../Experiments/MJLeanStudy.lean) constructs a witness word for each distinct mask and compares the predicted decoder charge with measured interpreter steps in [MJLean](Data/MJLean.csv). This weights masks uniformly within each state and length. Different byte distributions need separate estimates. Reproduce with `lake exe MaskPeakStudy MJLean | cmp - Research/Data/MJLean.csv`.

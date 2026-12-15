# A nondominated schedule that no weighted sum selects

## Two partial orders

[WaveProfiles](../RCompress/Algorithms/Waves/WaveProfiles.lean) instantiates the [generic recurrence](WaveFrontier.md)
with issue count and either the maximum forwarding depth or the
sum of forwarding stages. The menu for exponent R contains modes
of the same width 2^R with depths zero through R. This keeps
the physical lane capacity fixed even when different issues pay
different substitution costs.

Every retained point has a different issue count and a different
second coordinate. With the maximum-depth objective the latter
ranges from zero through R. Thus `peaks` bounds the number of
retained labels by R+1 per prefix. Traceback storage and the work
of pruning transient rows are separate.

## A strict limitation of weighted choice

For four operations at distance one under R = 2, the total-stage
frontier includes (4,0), (3,1) and (1,2). The middle point uses
two singleton issues and one two-byte issue. Let a and b be
nonnegative respective prices. To prefer (3,1) to (4,0) requires
b ≤ a. To prefer it to (1,2) requires 2a ≤ b. Only the all-zero
choice permits both. `four` and `unsupported` verify the instance,
including its nondominance with respect to *all* schedules. The
inequalities also explain the obstruction for real weights. The
Lean theorem quantifies over natural weights.

## Checks and use

[WProfileStudy](../WProfileStudy.lean) records one row per surviving price for five trace patterns,
six lengths, four widths and two objectives. Among the 421 points
for the total-stage objective, 89 have no supporting nonzero pair
in the integer box zero through 32. All 258 peak-stage points have
one. Absence in this finite test is not a general proof of
non-support. The four-byte theorem gives the unbounded result.
Reproduce [WProfile](Data/WProfile.csv) with `lake exe WProfileStudy | cmp - Research/Data/WProfile.csv`.

Retain all points before applying an application-specific bound.
For instance, a budget of one total stage makes the middle
four-byte point the best available issue count, despite its
absence from the weighted optima.

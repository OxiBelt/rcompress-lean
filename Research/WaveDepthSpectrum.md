# Exact frontier when depth is a peak

## Separate resource question

The [total-stage spectrum](WaveStageSpectrum.md) accumulates every
issued stage. Here the second coordinate is the greatest number of
substitution stages permitted in a single issue. The first coordinate
remains issue count. Let the menu width be 2^R and let l(n) denote the
least nonnegative k with n ≤ 2^k, including l(0) = 0.

For unit distance there is one point

    (ceil(n / 2^k), k)

for every k from zero through min(R,l(n)). The count decreases
strictly between adjacent levels until either the menu or a single
issue is reached. The general peak bound R+1 is attained when the
input is sufficiently long. Shorter inputs need only min(R,l(n))+1
prices at most.

## Proof and use

[DepthSpectrum](../RCompress/Algorithms/Waves/DepthSpectrum.lean) proves the per-issue capacity bound against arbitrary valid
schedules of unit chains. It also builds a schedule of the claimed
cost on any admitted trace of that length by using chunks of at most
2^k lanes at depth k. The construction is an upper bound for mixed
distances, where a smaller depth can suffice. In the unit case the
matching lower bound and strict count decrease give the exact
frontier. For all traces a higher depth than the useful maximum
cannot improve on a single issue when the width already fits.

[WPeakStudy](../WPeakStudy.lean) checks the unit frontier against general optimization and
executes the candidate plans under a preset on both types of trace.
At n = 64 and width 64 all seven levels are useful for the unit
chain. The mixed source needs only six nondominated prices.
Reproduce all 374 tested pairs in [WPeak](Data/WPeak.csv) with `lake exe WPeakStudy | cmp - Research/Data/WPeak.csv`.

The direct formula uses constant arithmetic per query and can
represent the final clipped wave separately. It assumes a common
width and all depths through R. A latency model charging every
stage must use the sum or another justified criterion.

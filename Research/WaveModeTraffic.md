# Exact historical request and weighted extension budgets

## Dependency traffic

At level j a read needs age at least a = 2^j. A slot at that
age cannot already exist in the first a steps. The
[relative cutoff](WaveRollingLimits.md) permits no query at
all if 2a ≥ W. Otherwise the total at that level on n bytes
is at most max(0,n−a). In a unit-distance chain the unsaturated
distance is exactly a whenever the needed old cell exists.
This gives equality at every active level simultaneously.

[ModeTraffic](../RCompress/Algorithms/Waves/ModeTraffic.lean) counts the conditional historical requests. At dyadic
width W = 2^R and d ≤ R−1 levels, if 2^d ≤ 2n the worst sum is

    d n − (2^d−1).

This is the maximum number of indexed reads. The bank also
attempts d pushes per position, including inert zero-capacity
columns. An implementation that unconditionally reads a masked
lane has a different physical cost.

## Price extensions

On a valid program, each positive-width mode permits at least
the singleton ending issue. The earliest predecessor always
has a feasible prefix by repeated singleton use. Therefore
the weighted algorithm as specified tries exactly n times the
number of positive-width menu entries, including duplicates.
This count concerns price extensions before the minimum is
selected. It excludes pointer updates, comparisons inside a
Pareto filter and all byte materialization.

[WTrafficStudy](../WTrafficStudy.lean) instruments live bank ages and checks numerical counts
independently on short inputs. At width 128, six historical
levels and 4,096 operations the upper count is 24,513 reads.
Distance three uses 20,387. The eight positive modes still give
32,768 possible extensions. Reproduce [WTraffic](Data/WTraffic.csv) with `lake exe WTrafficStudy | cmp - Research/Data/WTraffic.csv`.
A future implementation should optimize these two costs
separately and charge any new filters used to skip trials.

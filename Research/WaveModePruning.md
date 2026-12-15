# Skipping redundant price lookups

## A fee-first scan

Order modes by nondecreasing fee. Compute their legal suffix
lengths at a common endpoint. Walk the list with a record
initially zero. Issue a price query only if the new length
strictly exceeds the record, and update the record in that case.

An earlier proposal reaching at least as far reads an earlier
or equal prefix. Prefix prices are nondecreasing, so it offers
a weakly smaller result. [ModePruning](../RCompress/Algorithms/Waves/ModePruning.lean) states the required dominance
law for an arbitrary optional price and proves minimum
preservation in `preserve`. The retained lengths strictly
increase, giving at most min(menu size, maximum width) queries.

## What can fail

With strictly increasing fees each retained candidate can win
uniquely for some nonincreasing price as a function of age.
`exposes` constructs the separating step function. This is a
minimality result in a wider class than the actual schedule
prices. With equal fees the scan remains correct but a later
longer candidate may render an earlier one redundant.
`unsorted` shows how reversing two equal-reach modes can change
the minimum from one to three. Sort a prepared menu once or
verify fee order before enabling the optimization.

## Experiment and costs

[WPruneStudy](../WPruneStudy.lean) exhausts widths zero through four at every position of
vectors through seven entries. It checks coverage for both
fee profiles and verifies each separating price for strict
fees. In the seven-mode strict case, 145,240 of 437,500
positive entries survive across 78,125 vectors. Reproduce
[WPrune](Data/WPrune.csv) with `lake exe WPruneStudy | cmp - Research/Data/WPrune.csv`. These vectors are intentionally arbitrary,
including ones that no actual operation stream can generate.
A port pays one comparison per mode and may branch or use a
mask. Whether that cost is recovered depends on the price
history and candidate extension costs.

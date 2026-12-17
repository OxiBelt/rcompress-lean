# Select a destination before transferring bytes

[DirectRoute](../RCompress/Algorithms/Reservation/DirectRoute.lean) uses the available source length, which is prior occupancy plus staged output size. It may exceed the window even though the controller never does. Taking a minimum with the window gives precisely the combined capped demand. [Uniqueness](ReservationRemaining.md) equates the direct state to the serial release. The resulting capacity is at least the current one, and the accessible suffix suffices to populate it.

[NXRouteStudy](../Experiments/NXRouteStudy.lean) checks partially filled and saturated base rings in [NXRoute](Data/NXRoute.csv). In the 32,768-slot profile a single packet can bypass fourteen intermediate allocations. Reproduce with `lake exe GrowthCommitStudy NXRoute | cmp - Research/Data/NXRoute.csv`.

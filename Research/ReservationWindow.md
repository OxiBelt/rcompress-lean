# Realized prices at fixed decoder ceilings

[WindowPrices](../RCompress/Algorithms/Reservation/WindowPrices.lean) applies the [solver equality](ReservationExact.md) and uniqueness of minima to both [power growth](ReservationDoubling.md) and the [rounded construction](ReservationControls.md). At target 32 the history [32,15,7,3,1] costs 58 slots, compared with 63 and 84. Lean checks this small witness by kernel reduction. Larger numbers below are executable results.

[NNWindowStudy](../Experiments/NNWindowStudy.lean) separates invalid baselines with a flag in [NNWindow](Data/NNWindow.csv). With factors 2, 3, 4 at 32,768 the optimum takes 15 events and 65,520 writes. Powers take 16 and 65,535. Rounded growth takes 15 and 98,272. With factors 3/2, 5/2, 9/2 the optimum takes 24 events and 98,262 writes against 24 and 114,632 for the rounded rule. Powers violate the tighter memory budget.

The objective is total writes at the specified ceiling subject to all intermediate constraints. No event-count objective or universal throughput ranking is implied. An offline table shared across decoders and one allocated afresh per stream have very different costs. Reproduce with `lake exe GrowthRecoveryStudy NNWindow | cmp - Research/Data/NNWindow.csv`.

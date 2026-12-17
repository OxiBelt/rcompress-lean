# One cursor for all finite targets

[ForwardCursor](../RCompress/Algorithms/Reservation/ForwardCursor.lean) starts with row zero, cursor zero and no probes. On a successful append the cursor becomes the winning index. Every failed candidate remains infeasible at every subsequent target. The winner itself must remain available. With v positive rows complete and cursor j, the exact cumulative count is v+j. The algorithm needs neither a priority queue nor a monotone array of reach values.

[NNCursorStudy](../Experiments/NNCursorStudy.lean) records successful prefixes in [NNCursor](Data/NNCursor.csv). On small inputs it also executes a fresh scan for each row. The large-input restart count sums the winning index plus one for each accepted row. At 32,768 slots in the 2, 3, 4 case it totals 268,451,840. This comparison counts price probes only. Failure scans are excluded here. Reproduce with `lake exe GrowthTableStudy NNCursor | cmp - Research/Data/NNCursor.csv`.

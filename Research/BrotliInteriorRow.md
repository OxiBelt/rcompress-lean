# A physical witness against two extreme solutions

[AnchorWitness](../RCompress/Formats/Brotli/Snapshots/Order/AnchorWitness.lean) uses nine original labels. The first 16-position page contains 0 and 1 with zero padding. The next contains 0 through 7 twice. Fourteen pages contain all nine labels with zero padding. The final four entries all equal 8. Slide label 8 into position 0, 2 or 8 of the otherwise increasing order.

| Position | P | w | S | Directory | Payload | Total |
|---|---|---|---|---|---|---|
| 0 | 62 | 0 | 62 | 13 | 124 | 137 |
| 2 | 61 | 2 | 63 | 13 | 123 | 136 |
| 8 | 60 | 4 | 64 | 15 | 122 | 137 |

The last step reduces the payload by one but increases the header by two. Crossing 64 increases every endpoint from six to seven bits. The initial hand calculation predicted 138 at position 4. Actual replay exposed 139, confirmed by 15 directory bytes plus 124 payload bytes. The checked fixture retains this secondary boundary as well as the main counterexample.

[MPBadStudy](../Experiments/MPBadStudy.lean) records all nine emitted directory and payload vectors in [MPBad](Data/MPBad.csv). Each vector uses decimal bytes separated by dots. This layout is internal to the mask cache. Reproduce with `lake exe TailWitnessStudy MPBad | cmp - Research/Data/MPBad.csv`.

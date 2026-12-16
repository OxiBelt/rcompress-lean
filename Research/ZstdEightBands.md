# Ten endpoint witnesses using only eight distributions

[ThresholdWitnesses](../RCompress/Formats/Zstd/Huffman/Reduction/ThresholdWitnesses.lean) condenses the price sweep into the following dispatch list. Use the first right endpoint at least as large as a. At accuracy five the signed counts are [k,32−k].

| Origin interval | k | Right endpoint price in bytes |
|---|---:|---:|
| 0–1 | 5 | 5 |
| 2–4 | 5 | 6 |
| 5–9 | 10 | 7 |
| 10–18 | 17 | 8 |
| 19–31 | 21 | 9 |
| 32–49 | 25 | 10 |
| 50–78 | 27 | 11 |
| 79–121 | 29 | 12 |
| 122–187 | 30 | 13 |
| 188–240 | 30 | 14 |

The first two bands and the last two bands share tables. Selection can use a short threshold search. The bounds refer to the description, independently of the price of a literal section using it. The optimality of the full search does not by itself transfer to a compressed dispatch table.

[KOCheckStudy](../KOCheckStudy.lean) retains the numerical endpoint witnesses in [KOCheck](Data/KOCheck.csv). Reproduce with `lake exe KOCheckStudy | cmp - Research/Data/KOCheck.csv`.

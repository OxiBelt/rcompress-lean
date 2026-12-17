# When output credit changes the preferred Brotli schedule

[CanterburyPlans](../RCompress/Algorithms/Reservation/CanterburyPlans.lean) proves the splitter and the decoder relation used by [OBTrialsStudy](../OBTrialsStudy.lean). The [external data](Data/GrowthCanterbury.csv) contain 1,056 rows. Each of eleven Canterbury members has four independent Brotli encodings, four delivery widths, two output budgets and three schedules. Read the frontier flag within a fixed file, quality, packet width and budget. Packet width affects other objectives and belongs in the workload key.

## Results

A single recording under doubling at exact credit returned the expected full byte array for each of 176 combinations. This checks 44,972,544 output bytes counting repeated packetizations. It covers 45,461 individual packet deliveries. Repricing uses the proof for accepted recordings. Each of the six modeled configurations is derived from the same events. These are not six independent decompression experiments.

| Nondominated policies | Exact output allowance | Common 1,100,000-byte allowance |
|---|---:|---:|
| Terminal alone | 133 | 4 |
| Minimax alone | 8 | 136 |
| Terminal and minimax | 3 | 2 |
| Minimax and doubling | 0 | 2 |
| All three | 32 | 32 |

In 126 of the 176 cases, raising the allowance changed the sole choice from terminal to minimax. In another five the membership changed in other ways. No vote across files is used to prescribe a universal strategy. The exact allowance assumes advance knowledge of the output length or a previous successful pass. A format header that does not promise a length cannot supply this information by itself.

For example, the first 64-byte packet workload for `alice29.txt` at quality zero has a 152,089-byte output. At exact credit, the terminal plan charges 454,682 requests and a peak of 228,133 cells. Minimax charges 564,678 requests and 283,159 cells. At the common allowance, terminal charges 700,336 requests and 412,498 cells, while minimax charges 674,731 requests and 393,212 cells. Both request and peak ordering reverse.

| Packet bytes | Calls | Output bytes delivered while still live | Output bytes on terminal delivery |
|---:|---:|---:|---:|
| 64 | 39,662 | 11,106,484 | 136,652 |
| 512 | 4,977 | 11,058,507 | 184,629 |
| 4,096 | 642 | 10,676,586 | 566,550 |
| 16,384 | 180 | 9,570,192 | 1,672,944 |

Counts in this table sum one pass over 44 encoded streams for each width. Terminal delivery avoids a history transfer. It still pays for output production and delivery. The history objective consists of growth count, cumulative slots, put or replacement requests, maximum live cells and maximum transient cells. Counts exclude allocator details, queue maintenance, suffix reprocessing, data movement outside the history and hardware throughput. The `excess` column is the number of stable put requests beyond one capacity per batch. It was zero in every external row. The separate controls include deliberately large raw blocks that make it positive.

## Reproduction

Prepare the complete members and quality 0, 4, 6 and 11 encodings following the [corpus protocol](Corpus.md#brotli). The pre-existing vectors were generated with Brotli CLI 1.2.0. No corpus payload is committed. Reproduce from the repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build OBTrialsStudy
f=.research-cache/GrowthCanterbury.replay.csv
.lake/build/bin/OBTrialsStudy .research-cache/corpus/*.bin > "$f"
cmp "$f" Research/Data/GrowthCanterbury.csv
awk -F, 'NR==1 || (NR-2)%6==0{print $1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11}' "$f" > "$f.log"
awk -F, '{print $1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$12}' Research/Data/Rolling.csv | cmp - "$f.log"
```

All eleven shared fields matched the [earlier rolling study](BrotliRolling.md), including the first delivery position and repeated input exposure. Only the repository LICENSE and generated examples are needed for the smaller deterministic controls in [OBTrials](Data/OBTrials.csv). The workflow runs those controls. Reproduce them with `lake exe OBTrialsStudy | cmp - Research/Data/OBTrials.csv`.

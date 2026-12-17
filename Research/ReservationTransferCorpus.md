# Qualify compact decoding and count useful DEFLATE transfers

[ReplayCoverage](../RCompress/Algorithms/Reservation/ReplayCoverage.lean) sums stable and replacement traffic from the nonterminal groups. Its accounting theorem is independent of the corpus. [ODCorpusStudy](../ODCorpusStudy.lean) checks byte equality and compares the following workloads in the [complete results](Data/TransferCorpus.csv). These are executable Lean experiments. No native performance was measured.

## Independent inputs

The experiment uses the archived [Canterbury protocol](Corpus.md). The [digest list](Data/TransferVectors.sha256) identifies all 242 source, dictionary and wire files. Each row without a token count records a successful complete input comparison at exact output credit. The same source member can occur in several codec, level or window trials.

| Wire | Cases | Input to the scheduled reader |
|---|---:|---|
| Raw DEFLATE | 33 | GNU gzip body at levels 1, 6, 9, minimax schedule and groups of 512 |
| gzip | 33 | The corresponding whole member, terminal schedule and groups of 1,024 |
| zlib | 33 | pigz at the same levels, minimax schedule and groups of 512 |
| Zstandard | 55 | Levels 1, 3, 9, 19 and the 16 KiB window without content size, HTTP policy and doubling |
| Brotli | 44 | Qualities 0, 4, 6 and 11, terminal schedule and 512-byte packets |
| Shared Brotli | 11 | Independently compressed 2,048-byte prefixes with matching serialized dictionaries, minimax and seven-byte packets |

The shared cases use the dictionary-compressed CLI files. They do not test the outer archive. Keep the [crossing disagreement](SharedDictionary.md#reproduction-and-interoperability) as a separate result. Repeated input or use of a corresponding raw body is deliberate. The output count sums the trials over eleven distinct members.

## When does the write reduction occur?

The driver checks the extracted gzip body and the zlib header before using the empty-history model. It also requires an actual successful powers-of-two replay at 256 tokens whose row list matches its forecast. Each of the 66 such bodies is repriced at seven group widths and three policies. A group width is measured in tokens. Each row records the largest private output group including the terminal group. This is separate from the transient ring peak.

| Tokens per group | Configurations with fewer requests out of 198 | Shortened transfers | Requests avoided over those configurations | Largest staged bytes |
|---:|---:|---:|---:|---:|
| 32 | 0 | 0 | 0 | 8,256 |
| 127 | 0 | 0 | 0 | 31,640 |
| 128 | 0 | 0 | 0 | 32,187 |
| 256 | 0 | 0 | 0 | 53,676 |
| 512 | 0 | 0 | 0 | 54,753 |
| 1,024 | 18 | 30 | 358,626 | 56,091 |
| 4,096 | 18 | 66 | 2,436,540 | 101,766 |

All positive cases came from the `ptt5` member. They include both body sources, all three levels and all three policies. At 4,096 tokens the level-six zlib body had ten transfers. With the terminal schedule its request count fell from 434,870 to 282,202, with a maximum staged group of 96,207 bytes. At widths 256 and 512 a large staged group sometimes coexisted with zero savings. A terminal group requires no transfer and a growing destination already drops dead writes.

For each file, body source, level and group width, the `front` flag compares allocation count, replacement slots, compact write requests and transient ring peak. All schedules with identical nondominated charges remain. Width is part of the workload key. Larger groups can increase private storage and change delivery time. A sum of savings over several policies cannot be realized by running a single policy once. No conclusion about CPU time or compression ratio follows from the observed accounting.

## Replay

Generate the corpus files from the [protocol](Corpus.md), including the dictionary section. For zlib, persist the output of the documented pigz command in addition to checking it. From the repository root run

```bash
set -euo pipefail
export LC_ALL=C
for f in .research-cache/corpus/*.bin
do
  for level in 1 6 9
  do
    pigz -z -n -p 1 -"$level" -c < "$f" > "$f.$level.zz"
  done
done
(cd .research-cache/corpus && sha256sum --quiet -c ../../Research/Data/TransferVectors.sha256)
lake build ODCorpusStudy
.lake/build/bin/ODCorpusStudy .research-cache/corpus/*.bin > .research-cache/TransferCorpus.replay.csv
cmp .research-cache/TransferCorpus.replay.csv Research/Data/TransferCorpus.csv
```

The smaller workflow uses fixed external vectors and a trained maximum-copy control in [ODCorpus](Data/ODCorpus.csv). Reproduce those with `lake exe ODCorpusStudy | cmp - Research/Data/ODCorpus.csv`.

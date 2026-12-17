# Reference DEFLATE, gzip and zlib controls

[GrowthVectors](../RCompress/Algorithms/Reservation/GrowthVectors.lean) stores complete GNU gzip 1.14 and pigz 2.8 with zlib 1.3.2 byte streams, produced independently from the first 0, 7, 64, 384 and 1,024 bytes of the repository LICENSE. The full file has SHA-256 `a350f3b16e554c2aa5aff93f465476c4c1438b78b0d68c17217e80f4ad3c08e8`. The fixed ten-byte gzip header and two-byte zlib header offsets are specific to these fixtures. All five pairs have matching DEFLATE payloads. The first three are fixed blocks and the last two dynamic.

Recreate the original evidence with the named tools on Linux, using the repository root as the working directory.

```sh
mkdir -p .research-cache/adapter-vectors
for n in 0 7 64 384 1024
do
  f=.research-cache/adapter-vectors/$n
  head -c "$n" LICENSE > "$f.txt"
  gzip -n -9 -c "$f.txt" > "$f.gz"
  pigz -p 1 -n -9 -z -c "$f.txt" > "$f.zz"
  gzip -dc "$f.gz" | cmp - "$f.txt"
  pigz -dc "$f.zz" | cmp - "$f.txt"
done
```

[NYControlsStudy](../Experiments/NYControlsStudy.lean) uses the checked-in bytes and the original LICENSE prefixes, so replay itself requires only the Lean project. Results in [NYControls](Data/NYControls.csv) separate complete decodes, expected failures and exact tails across all growth policies. Truncation drops one byte. Credit is one byte short whenever the output is nonempty. The controls exercise both tree interpretations through the two raw entry points. External tools are used only as vector sources and an independent byte check. Reproduce with `lake exe ScheduledWrapStudy NYControls | cmp - Research/Data/NYControls.csv`.

# Decode independent Zstandard vectors with and without a content size

[ScheduledSamples](../RCompress/Algorithms/Reservation/ScheduledSamples.lean) embeds the seven wire samples. [NZCasesStudy](../Experiments/NZCasesStudy.lean) derives expected bytes from the repository LICENSE with SHA-256 `a350f3b16e554c2aa5aff93f465476c4c1438b78b0d68c17217e80f4ad3c08e8`. The two extended inputs each repeat its first 384 bytes 700 times. Each produces three compressed blocks. The known-size frame uses 278 bytes and the open-size frame uses 275, both decoding to 268,800 bytes. Their advertised windows differ.

Generate in an empty temporary directory with Zstandard CLI 1.5.7 from the repository root. The CLI is used only for fixture generation and byte comparison.

```sh
d=$(mktemp -d)
for n in 0 7 64 384 1024
do
  head -c "$n" LICENSE > "$d/$n.txt"
  zstd -q -T1 -9 --check -c "$d/$n.txt" > "$d/$n.zst"
  zstd -qdc "$d/$n.zst" | cmp - "$d/$n.txt"
done
for i in $(seq 1 700)
do
  cat "$d/384.txt"
done > "$d/repeat"
zstd -q -T1 -9 --check -c "$d/repeat" > "$d/repeat.zst"
zstd -q -T1 -9 --check --no-content-size -c "$d/repeat" > "$d/repeat-open.zst"
zstd -qdc "$d/repeat.zst" | cmp - "$d/repeat"
zstd -qdc "$d/repeat-open.zst" | cmp - "$d/repeat"
```

The compared checks and block counts appear in [NZCases](Data/NZCases.csv). A checksum refusal test mutates the last byte. This only tests that specific change. Reproduce with `lake exe ScheduledZstdStudy NZCases | cmp - Research/Data/NZCases.csv`.

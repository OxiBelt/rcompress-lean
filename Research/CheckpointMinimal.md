# An exact raw separator after a common block

[RawKeyMinimum](../RCompress/Algorithms/Checkpoint/RawKeyMinimum.lean) locates the first unequal backwards observation after the common block. The corresponding length-three copy can be encoded as a fixed final block, and its first output byte or acceptance distinguishes the histories. Any shorter input has insufficient reach to expose the differing slot. The wire-language equivalence converts the information lower bound and inverse directly to this setting. The minimum is in complete raw input bytes for the specified window, output credit and starting alignment.

[NFWitnessStudy](../Experiments/NFWitnessStudy.lean) covers distance tiers around 16 and 4,096, plus the largest legal distance. In [NFWitness](Data/NFWitness.csv), the first history byte is 65 or 66, the remaining old bytes are 19, then each emitted literal is 77. Wire and complete output columns are dash-separated decimal bytes. System zlib 1.3.2 matched both outputs of every vector, with exact endpoints. That independent decoder check is separate from the Lean theorem. Reproduce the CSV with `lake exe CheckpointReplayStudy NFWitness | cmp - Research/Data/NFWitness.csv`.

Use the standard zlib binding solely as an external decoder for these generated vectors.

```sh
python3 -c '
import csv, sys, zlib
rows = list(csv.DictReader(sys.stdin))
print(zlib.ZLIB_RUNTIME_VERSION, len(rows))
for row in rows:
    raw = bytes(map(int, row["wire"].split("-")))
    for first, column in [(65, "leftOutput"), (66, "rightOutput")]:
        history = bytes([first]) + bytes([19]) * (int(row["prior"]) - 1) + bytes([77]) * int(row["emitted"])
        expected = bytes(map(int, row[column].split("-")))
        stream = zlib.decompressobj(wbits=-15, zdict=history)
        out = stream.decompress(raw) + stream.flush()
        assert stream.eof and not stream.unused_data and not stream.unconsumed_tail and out == expected, row
print("all raw outputs and boundaries matched")
' < Research/Data/NFWitness.csv
```

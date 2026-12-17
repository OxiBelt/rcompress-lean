# Inspect at most five byte positions

[EditWitness](../RCompress/Formats/Container/Profiles/EditWitness.lean) charges one position inspected on traversal to the fifth byte. On a longer stream the byte suffix bypasses inspection. The bound is exact for the given sequential algorithm. A random-access edit with a known complete header may instead address just the fifth byte. Empty packet traversal, copying and output transmission have separate costs.

[NKProbeStudy](../Experiments/NKProbeStudy.lean) checks the number of changed values, inspection count and residual output on a common continuation in [NKProbe](Data/NKProbe.csv). The input includes packet sequences much longer than the byte bound. Do not infer constant total transport work from a bound on field inspection. Reproduce with `lake exe ProfileConversionStudy NKProbe | cmp - Research/Data/NKProbe.csv`.

# Synthesizing witnesses for both maxima

[PathWitness](../RCompress/Formats/Brotli/Snapshots/PathWitness.lean) takes the first child maximizing its local charge plus the child's continuation value. Reconstitute a representative byte and repeat at the successor. The resulting length and charge are proved simultaneously. Composing this witness with source ranking realizes the inverse maximum at a legal index.

The constructive reference recomputes shorter peak rows as it descends. This can cost quadratic work in the requested length. For a generator producing many test cases, retain one row per length and read it back while walking the chosen path. This setup is outside the ranker's measured cost.

[MJRealStudy](../Experiments/MJRealStudy.lean) replays the emitted bytes and saves their decimal octets separated by dots in [MJReal](Data/MJReal.csv). The rank and both charges permit independent replay without rerunning the optimizer. Reproduce with `lake exe MaskPeakStudy MJReal | cmp - Research/Data/MJReal.csv`.

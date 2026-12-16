# Exact entry thresholds for sections and blocks

[PhaseChanges](../RCompress/Formats/Zstd/Templates/PhaseChanges.lean) distinguishes a raw literal section from a raw block. A literal section pays a one-, two- or three-byte raw header. A compressed block also needs the zero sequence count, whereas a raw block can store the source directly after its three-byte header.

For fresh literal offers at n = 16, origin zero can tie. At n = 32 origin 240 can tie. At block level n = 38 is still a tie for that high origin. A reused section can tie at six and a reused block at ten. These inequalities compare against raw storage. Constant inputs may make a run-length alternative much cheaper, and an investment that merely ties today can pay off later.

[KPPhaseStudy](../KPPhaseStudy.lean) gives separate section and block prices in [KPPhase](Data/KPPhase.csv). Reproduce with `lake exe KPPhaseStudy | cmp - Research/Data/KPPhase.csv`.

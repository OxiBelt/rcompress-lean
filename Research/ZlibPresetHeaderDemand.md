# A constant-size query from the header

[DemandCode](../RCompress/Formats/Zlib/Preset/DemandCode.lean) computes zero demand when fewer than two raw bytes can fit, one when only identifier equality matters, and two for a three-byte raw allowance with at least three output slots. At four raw bytes cap CINFO+3 at seven. With five or more bytes use CINFO+3. The output-credit check comes before these last cases.

These values are demands in the decision space. They are neither the number of bytes of dictionary state nor the required output size. In particular, demand zero means that every candidate file within this very small budget fails.

[NBWindowStudy](../Experiments/NBWindowStudy.lean) compares the formula with the previous independent history reach and its literal rank. See [NBWindow](Data/NBWindow.csv). Reproduce with `lake exe PresetTierStudy NBWindow | cmp - Research/Data/NBWindow.csv`.

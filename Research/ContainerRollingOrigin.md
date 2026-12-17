# Show that a coded instruction preserves the oldest readable position

[StoredPrefix](../RCompress/Formats/Container/Rolling/StoredPrefix.lean) records the first accessible byte as delivered count minus occupied ring cells. Appending staged bytes increases logical size and available bytes together. For a history copy, use the already established equivalence to serial tape appends. A shared reference can append dictionary bytes before continuing at the same distance. Neither phase mutates the base.

This statement relies on no concurrent drain during an instruction. [OEBaseStudy](../Experiments/OEBaseStudy.lean) checks successive parser states for literal, full-distance and shared copies in [OEBase](Data/OEBase.csv). The active ring can still change when delivery is explicitly requested. Reproduce with `lake exe ChannelSpanStudy OEBase | cmp - Research/Data/OEBase.csv`.

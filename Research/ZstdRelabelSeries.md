# Relabel a complete syntactic series

[RedirectSeries](../RCompress/Formats/Zstd/Catalogue/Relabel/RedirectSeries.lean) uses the original byte count as a fixed block-parser bound and one frame of fuel per eight input bytes. Standard frames must satisfy both window caps, a representable destination and equal dictionary effects. Skippable frames never require a dictionary. The output cost is bounded by the input cost plus new selector widths minus the old minimum selector widths. Nonminimal old encodings can give extra savings.

[NIListStudy](../Experiments/NIListStudy.lean) measures identity costs and the alternative schedule across eleven series sizes in [NIList](Data/NIList.csv). The positive inputs start with minimum-width selectors, so the aggregate equation is exact. One fewer unit than the actual frame count is insufficient on every nonempty control. The syntax pass does not decompress blocks. Reproduce with `lake exe RelabelSeriesStudy NIList | cmp - Research/Data/NIList.csv`.

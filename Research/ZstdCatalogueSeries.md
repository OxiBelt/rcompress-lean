# Resolve complete and packetized frame series

[RegistrySeries](../RCompress/Formats/Zstd/Catalogue/RegistrySeries.lean) fixes one manifest for an ordered sequence of frames. Each frame resolves its own request, and the series concatenates its own ordered outputs. The theorem follows by equality of the two frame relations and the independently verified packet decoder. Failure of setup is distinguishable via the provision function before invoking the optional-result wrapper.

[NHSeriesStudy](../Experiments/NHSeriesStudy.lean) emits two checksummed frames with a skippable frame between them. It varies both IDs independently and splits the resulting bytes at every boundary. [NHSeries](Data/NHSeries.csv) includes the nine request pairs containing an unknown ID. In a long-lived client, provision once and use the prepared store across files while its immutable contract remains valid. Reproduce with `lake exe CatalogueStreamStudy NHSeries | cmp - Research/Data/NHSeries.csv`.

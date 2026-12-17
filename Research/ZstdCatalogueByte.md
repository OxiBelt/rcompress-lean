# Use the lookup-first path at frame opening

[RegistryStart](../RCompress/Formats/Zstd/Catalogue/RegistryStart.lean) checks the requested window before dictionary selection. For an admissible header it constructs the same split source, entropy tracks, empty ring and checksum accumulator. In pending frame mode only the opening result uses the specialized selector. Other modes continue with the reference transition. Equality of every cursor step permits arbitrary splits.

[NHStepStudy](../Experiments/NHStepStudy.lean) compares semantic header outcomes and complete byte startup using the actual 131,072-byte window header separately in [NHStep](Data/NHStep.csv). Synthetic oversized window cases confirm error priority when both constraints fail. The catalogue imposes no rule that dictionary content must fit inside the history window. Reproduce with `lake exe CatalogueStreamStudy NHStep | cmp - Research/Data/NHStep.csv`.

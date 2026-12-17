# Characterize selection of real formatted defaults

[DefaultBinding](../RCompress/Formats/Zstd/Catalogue/DefaultBinding.lean) specializes the existing policy theorem. Numeric zero follows the current [header interpretation](ZstdHeaderMenu.md) and does not authorize bypassing a configured source policy. Distinguish that decoder choice from the nonzero ID required inside a formatted file.

[NHDefaultStudy](../Experiments/NHDefaultStudy.lean) uses a table-bearing dictionary emitted by the [formatted writer](DictionaryWriter.md) with a constant eight-byte payload. Varying the value from 65 to 66 preserves its embedded number but changes its source. [NHDefault](Data/NHDefault.csv) checks both zero and named slots under all three scopes, plus a wrong slot. Reproduce with `lake exe CatalogueInstallStudy NHDefault | cmp - Research/Data/NHDefault.csv`.

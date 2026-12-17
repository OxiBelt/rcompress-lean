# Preserve all file results and numeric fault details

[RegistryReport](../RCompress/Formats/Zstd/Catalogue/RegistryReport.lean) folds the proven byte transition within each packet and then across packets, preserving early errors and the same end-of-file check. The exact result includes all associated fault arguments. The theorem covers the transactional file API. A delivery interface publishing output before a later checksum failure has a different observation.

[NHReportStudy](../Experiments/NHReportStudy.lean) checks every split against a single-packet reference and compares the entire error value. [NHReport](Data/NHReport.csv) stores the short public error codes for readability. The trial set includes 188 accepted partitions and 2,757 error partitions. The report optimization concerns dictionary selection only. Reproduce with `lake exe CatalogueStreamStudy NHReport | cmp - Research/Data/NHReport.csv`.

# Construct a legal receiver manifest

[ReceiverManifest](../RCompress/Formats/Zstd/Catalogue/Allocation/ReceiverManifest.lean) maps each source to the selected receiver ID. For a named formatted source the dictionary writer changes only its internal numeric field. For a raw source the new external binding is explicit. A target at slot zero preserves the existing source file. The proof combines source-level validity with distinct target slots.

[NJManifestStudy](../Experiments/NJManifestStudy.lean) includes raw, formatted and alternating inputs in [NJManifest](Data/NJManifest.csv). The catalogue scope is intentionally private. A reserved public assignment is bound to a particular external source and need not permit this exchange. Reassignment is valid only for receivers that install the updated manifest. Reproduce with `lake exe AllocationFileStudy NJManifest | cmp - Research/Data/NJManifest.csv`.

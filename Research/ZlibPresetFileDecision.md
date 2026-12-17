# A complete catalogue decoder for zlib

[CatalogueDecoder](../RCompress/Formats/Zlib/Preset/CatalogueDecoder.lean) checks the fixed header before making a choice. An unset preset bit invokes the bare decoder. A set bit requires all four identifier bytes. Only a parsed opening consults the index. The ordinary encoder and explicit-preset decoder are unchanged.

The preflight uses total file length because the API is for a complete input. A transport receiving packets cannot assume a short first packet is the complete file. A valid index also requires the catalogue approved for the enclosing protocol. The implementation does not fetch dictionary files or guess which protocol is in use.

[NCDecodeStudy](../Experiments/NCDecodeStudy.lean) substitutes every value at every position in one thirteen-byte ambiguous example under four credits, including the original byte as a control. [NCDecode](Data/NCDecode.csv) compares both classifiers. Some substitutions preserve a valid word. Reproduce with `lake exe CatalogueDecisionStudy NCDecode | cmp - Research/Data/NCDecode.csv`.

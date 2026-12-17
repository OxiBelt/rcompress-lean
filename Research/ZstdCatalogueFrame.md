# Require a manifest witness for every decoded frame

[RegistryFrame](../RCompress/Formats/Zstd/Catalogue/RegistryFrame.lean) replaces the policy callback in the frame semantics with the explicit manifest relation. Entropy tables, repeat offsets and content all originate from the selected dictionary. Even a plain block that reads no historical byte cannot bypass an explicit nonzero source request in this profile. Skippable frames contribute empty output.

[NHFrameStudy](../Experiments/NHFrameStudy.lean) exercises header values on both sides of the HTTP window cap, with raw and RLE block selection, named and omitted IDs and six grants. [NHFrame](Data/NHFrame.csv) includes synthetic semantic headers. The wire proof next imposes actual header grammar and series structure. General and HTTP limits remain separate as in [RFC 9659 §3](https://www.rfc-editor.org/rfc/rfc9659.html#section-3). Reproduce with `lake exe CatalogueStreamStudy NHFrame | cmp - Research/Data/NHFrame.csv`.

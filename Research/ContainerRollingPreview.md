# Preserve pending literal visibility and prior claims

[EarlyPreview](../RCompress/Formats/Container/Rolling/EarlyPreview.lean) separates the committed portion from the new part of a preview. When a claim ends beyond committed output, validate the entire pending prefix through that end. Then drop the already reported part. Checking only the new byte count can shift the insertion and checking no bytes for a zero request can skip the still-required visibility test.

The inspector can expose a literal prefix without reading an unresolved copy. It still preserves both context bytes. [OEPeekStudy](../Experiments/OEPeekStudy.lean) takes every byte cut of a raw and a coded example in [OEPeek](Data/OEPeek.csv), including requests that must pause or fail. Reproduce with `lake exe ChannelSpanStudy OEPeek | cmp - Research/Data/OEPeek.csv`.

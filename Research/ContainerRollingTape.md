# Read a delivery interval without flattening the history

[TapeInterval](../RCompress/Formats/Container/Rolling/TapeInterval.lean) forms one address per byte in the request. At committed length n, byte i is read at backward distance n−i. A positive distance within tape availability selects the same byte from the combined source as the full logical array. No copy of the preceding history is required.

The count is for abstract byte reads. A port can split the interval into circular spans followed by a local array segment. It must preserve the exact ordering and may not overread beyond the active cells. [OETapeStudy](../Experiments/OETapeStudy.lean) covers empty, saturated and wrapped rings with and without staged output in [OETape](Data/OETape.csv). Reproduce with `lake exe ChannelSpanStudy OETape | cmp - Research/Data/OETape.csv`.

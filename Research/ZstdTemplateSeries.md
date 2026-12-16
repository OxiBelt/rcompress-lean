# Equality for all complete and malformed frame series

[StreamDecode](../RCompress/Formats/Zstd/Templates/StreamDecode.lean) splits the standard frame-series path into parsing, per-frame transfer and concatenation. Frame equality propagates through all three with the original fuel and budget. The empty input rejection remains in force. A nonempty skippable frame is distinct from an empty byte string.

The experiment puts all sixteen skippable identifiers between frames with different parsers and block extents. A saturated decrement from a zero budget stays zero, so the short-budget control is expected to succeed only when both outputs are empty.

[KPPassStudy](../KPPassStudy.lean) records accepted, shortened and truncated cases in [KPPass](Data/KPPass.csv). Reproduce with `lake exe KPPassStudy | cmp - Research/Data/KPPass.csv`.

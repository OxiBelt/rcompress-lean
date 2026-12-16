# Lifting pair selection through arbitrary sequence sources

[FrameWriter](../RCompress/Formats/Zstd/Templates/FrameWriter.lean) uses the established block engine and its state transitions. The source supplies a proved sequence parse. Raw and RLE alternatives remain available at block level. At the largest block width the resulting stream is also bounded by the plain-frame encoder.

The frame declares a window of 131,072 bytes. The policy bound is 8,388,608 bytes under [RFC 9659 §3](https://www.rfc-editor.org/rfc/rfc9659.html#section-3). The proof concerns the Zstandard content coding with the modeled profile. HTTP negotiation and transport are outside the frame.

[KPFrameStudy](../KPFrameStudy.lean) pairs the identity source and a bounded greedy source with five requested widths, including clipping, in [KPFrame](Data/KPFrame.csv). Reproduce with `lake exe KPFrameStudy | cmp - Research/Data/KPFrame.csv`.

# Preserve the exact chunk stream

[WireInvolution](../RCompress/Formats/Container/Profiles/WireInvolution.lean) maps the fifth byte if present, leaving a shorter list unchanged. A valid syntax word keeps its signature, version test and entire serialized sequence. Conversely an accepted transformed word maps back by the involution, so invalid input cannot be repaired at this syntax layer. No directory offsets, integer spellings or content bytes are rewritten.

[NKWireStudy](../Experiments/NKWireStudy.lean) compares the full parser result with the mapped original for every flags value and ten suffixes in [NKWire](Data/NKWire.csv). The suffixes include zero padding, nonminimal varints, truncated fields and invalid chunk types. Reproduce with `lake exe ProfileConversionStudy NKWire | cmp - Research/Data/NKWire.csv`.

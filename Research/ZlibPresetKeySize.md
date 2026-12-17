# A key fits in the regenerated data length

[KeyBound](../RCompress/Formats/Zlib/Preset/KeyBound.lean) uses the information lower bound for arbitrary values at the fixed parse's touched positions. A complete output of length L can be stored as an integer below 2^(8L). Such a representation already permits reconstruction. If the key held more than L independent bytes it would contradict the proved lower bound. This argument is applied to the raw parse before filtering by the trailer.

Separate algebra bounds the oldest required source by the maximum distance. The address count is at most this contiguous extent. All four limits apply to successful keys. A failed or unparsed command stream is handled by the preflight and carries no promise of useful data.

[NDBoundStudy](../Experiments/NDBoundStudy.lean) uses repeated 64-byte commands at the full window distance. [NDBound](Data/NDBound.csv) varies output from one such command through twice the window. Reproduce with `lake exe ProjectTraceStudy NDBound | cmp - Research/Data/NDBound.csv`.

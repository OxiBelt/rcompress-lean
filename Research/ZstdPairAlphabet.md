# A movable sixteen-symbol Zstandard alphabet

[FlatWindow](../RCompress/Formats/Zstd/Huffman/Pairs/FlatWindow.lean) starts from the wire-level weight relation of [RFC 8878 §4.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.2.1). Choose a contiguous interval [a,a+15]. Emit a zeros and fifteen ones, then let the decoder infer the sixteenth one. The highest byte may be 255. The absent prefix consumes no code space but it still costs description bytes.

Direct transmission can describe at most 128 explicit weights, hence a ≤ 113. Including the initial count byte the length is 1 + floor((a+16)/2). A higher interval needs a compressed weight description or a previously installed book. Restrict dispatch to a known book or a separately validated header. A narrow input histogram alone gives no permission to reinterpret a received stream.

[KLWindowStudy](../KLWindowStudy.lean) checks inferred depth and direct decoding for [KLWindow](Data/KLWindow.csv). Reproduce with `lake exe KLWindowStudy | cmp - Research/Data/KLWindow.csv`.

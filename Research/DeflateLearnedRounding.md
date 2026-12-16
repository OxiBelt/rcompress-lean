# Exhibit a four-byte rounding loss

Consider four zero bytes with empty history. Encode the first zero
as a literal, then copy three bytes at distance one. Alternatively
emit four literals. The first spelling depends on a byte produced
within the source. The other can occupy one four-lane issue.

[LearnedRounding](../RCompress/Formats/Deflate/Learned/LearnedRounding.lean) gives a 113-bit header by its little-endian integer, derives
the syntax certificate using the verified reader and checks both
raw outputs and all 22 schedule pairs in the kernel. The resulting
frontiers concern every legal parse under this book, including
both hand-written candidates. The long integer represents the
transmitted fields themselves, excluding the three block bits.

[JStampStudy](../JStampStudy.lean) checks that the trainer on the copy path produces the
stated widths and header. Reproduce [JStamp](Data/JStamp.csv) with `lake exe JStampStudy | cmp - Research/Data/JStamp.csv`. The trainer
match is executable evidence. Direct reduction of the entire
training procedure stalled at the dense prefix-code optimizer.
The proof depends only on the transmitted certificate.

This four-byte input is intentionally small enough for an exhaustive
product. Its dynamic header is expensive. No assertion of global
compression ratio across other block types follows.

# Preserve full wrapper decoding on arbitrary input

[NibbleWrap](../RCompress/Formats/Deflate/Coupled/NibbleWrap.lean) changes only the raw reader under the wrapper. The
[arbitrary-input equality](DeflateNibbleDecode.md) allows
the stream caller to choose both the history and the window.
Zlib retains FCHECK, FDICT and Adler verification. Gzip keeps
its header interpretation, CRC and size checks. An induction
over member fuel propagates the remaining output credit.

No wrapper dispatch assumes a fresh history for zlib. A
dictionary identifier covers the full supplied dictionary,
even when the compressed body happens to use no references.
Preserve rejection of a missing or mismatched dictionary.

[KNGzipStudy](../KNGzipStudy.lean) varies empty and nonempty outputs, single and
concatenated members, metadata with FHCRC, bare zlib and
two preset choices. [KNGzip](Data/KNGzip.csv) records the resulting decisions.
These are one-shot and member readers. Packet implementations
still need their own state and budget contracts. Reproduce with `lake exe KNGzipStudy | cmp - Research/Data/KNGzip.csv`.

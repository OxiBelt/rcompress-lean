# Bounded label bytes for independent pages

[BitSlabs](../RCompress/Formats/Brotli/Snapshots/Pages/BitSlabs.lean) packs each contiguous slice independently at its own smallest unsigned width. The cost of a slice of r entries and stride w is ceil(rw/8) bytes, including its final byte rounding. Since w ≤ 8, the payload is never longer than r. The earlier reassembly theorem then bounds the sum over all slices.

The reference directory stores a 16-bit absolute byte start and an eight-bit stride. The size guard measures the packed data. A larger number of logical positions can still pass if labels are sufficiently narrow. The three-byte descriptors are additional retained storage and are not part of the payload bound.

[MLCodecStudy](../Experiments/MLCodecStudy.lean) tests five constant magnitudes with three page sizes in [MLCodec](Data/MLCodec.csv). These trials include repeated zeros, for which an entire data segment can occupy no bytes. Reproduce with `lake exe LabelPagesStudy MLCodec | cmp - Research/Data/MLCodec.csv`.

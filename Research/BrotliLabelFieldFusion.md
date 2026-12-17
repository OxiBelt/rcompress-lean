# A single window for adjacent fields

[ReadConsecutive](../RCompress/Formats/Brotli/Snapshots/Pages/ReadConsecutive.lean) splits the independent bit-list specification at the field boundary. The low part has its requested length. Evaluating the concatenation yields the shifted sum. For adjacent array entries, bounding each field by its radix recovers the first by remainder and the second by quotient.

The combined window can have a different alignment from either field. It can contain zero-width components. The proof uses an enclosing bit-length premise and the existing byte extractor, without reading a machine word past the end. The case of a single first endpoint needs no predecessor fetch.

[MLCombStudy](../Experiments/MLCombStudy.lean) covers each ordered pair of ten field widths between zero and 31 at eight offsets. The values in [MLComb](Data/MLComb.csv) include the logical spans of the concrete extractor, which can inspect a partial boundary byte even when a separately requested width is zero. Reproduce with `lake exe LabelEndpointsStudy MLComb | cmp - Research/Data/MLComb.csv`.

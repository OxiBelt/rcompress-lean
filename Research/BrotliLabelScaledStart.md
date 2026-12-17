# A directory of packed endpoints and label bytes

[ScaledStart](../RCompress/Formats/Brotli/Snapshots/Pages/ScaledStart.lean) constructs the same sequence of page data arrays as the explicit directory. Compute a prefix sum over the page strides. A single packed array of those cumulative values gives the preceding sum and the following sum at any page number. Their difference recovers the width. Multiply the preceding sum by the page unit to obtain the byte start.

For example, on one synthetic 32,768-label input with 256 labels per page the original descriptor array occupies 384 bytes. The packed endpoint array uses 144 alongside the same 8,192 data bytes. These numbers depend on the width sequence. The next step proves optional lookup for every input, independently of the observed counts.

[MLStartStudy](../Experiments/MLStartStudy.lean) compares each reconstructed pair to a running byte cursor and the independently packed segment in [MLStart](Data/MLStart.csv). Zero demand and partial final blocks are included. Reproduce with `lake exe LabelEndpointsStudy MLStart | cmp - Research/Data/MLStart.csv`.

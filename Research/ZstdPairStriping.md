# An optimal width-parametric issue schedule

[LaneTiming](../RCompress/Formats/Zstd/Huffman/Pairs/LaneTiming.lean) defines a schedule independently by two constraints. Flattening the rows must give exactly the original stream in order, and every row must fit w slots. The capacity inequality bounds every schedule from below. The take-and-drop construction has unused capacity strictly below w, which proves minimality even when the last stripe is short.

For B physical bytes the round count is ceil(B/w). An admitted n-symbol stream therefore needs ceil((floor(n/2)+1)/w) groups. The terminal predicate and final ordering are separate operations. The executable list partition is an abstract SIMD model. Native code can derive the offsets arithmetically, with scalar handling for the final short stripe.

[KLLaneStudy](../KLLaneStudy.lean) exercises odd and power-of-two widths in [KLLane](Data/KLLane.csv). Reproduce with `lake exe KLLaneStudy | cmp - Research/Data/KLLane.csv`.

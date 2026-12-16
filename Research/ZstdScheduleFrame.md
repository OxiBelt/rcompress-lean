# A minimum-price plan inside a legal frame

[PlannedFrame](../RCompress/Formats/Zstd/Templates/Schedule/PlannedFrame.lean) combines the indexed result, reconstruction, block shape and the standard plain header. The predicted body cost is attained and the frame length is exactly six more. The plain baseline bounds it by six plus source length plus three bytes per chunk.

To exclude a wrong shorter success, lift a hypothetical result to a larger budget. The established exact reader must return both that result and the full original at this budget. Equality contradicts the assumed short credit. This rules out partial success being passed off as a smaller valid stream.

[KQFrameStudy](../KQFrameStudy.lean) records both predicted and actual frame sizes in [KQFrame](Data/KQFrame.csv). Reproduce with `lake exe KQFrameStudy | cmp - Research/Data/KQFrame.csv`.

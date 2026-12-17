# A mixed-radix address for interior marks

[ClippedRequests](../RCompress/Formats/Brotli/Segmentation/ClippedRequests.lean) separates what the worker needs to emit from what the next worker needs to know. The flag at a position is read before consuming its byte. Thus the last tag contributes no information to this worker's four flags. Earlier tags can be clipped once their requests reach the end of the quartet.

Use all five values for digit zero. For digit one merge classes 2 and 3 and map class 4 to 3. For digit two merge 1, 2 and 3 and retain separate labels for 0 and 4. The address is the first digit plus five times the second clipped label plus twenty times the third. A fixed set of simple operations replaces an extra 625-entry rank table.

[MFMarkStudy](../Experiments/MFMarkStudy.lean) holds each prefix fixed while varying all five final tags. The separate exit counts in [MFMark](Data/MFMark.csv) demonstrate why this simplification must stay local to the interior path. Reproduce with `lake exe BrotliTilesStudy MFMark | cmp - Research/Data/MFMark.csv`.

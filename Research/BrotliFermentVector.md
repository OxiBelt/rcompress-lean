# Combine terminal Ferment and staged Shift decoding

[SinglePassCalls](../RCompress/Formats/Brotli/Segmentation/SinglePassCalls.lean) looks up the leader's requested width using the common mask. It performs the terminal edit at the current output byte, so no other follower bytes are needed as payload. The classification and width metadata remain necessary.

[MEClampStudy](../Experiments/MEClampStudy.lean) exhausts the first two octets for two modes at four input lengths. Its stream portion is a separate cross-check at the reference writer boundary. The dictionary-level census already includes the empty outputs. Reproduce with `lake exe BrotliFragmentsStudy MEClamp | cmp - Research/Data/MEClamp.csv`.

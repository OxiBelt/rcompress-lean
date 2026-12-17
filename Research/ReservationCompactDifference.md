# Translate observed excess into an exact saving

[CompactPrices](../RCompress/Algorithms/Reservation/CompactPrices.lean) reconstructs the original before-and-after capacities while executing the shorter updates. The pointwise equality lifts through a sequence of arbitrary packet cuts. This proves that the `excess` definition in the [corpus study](ReservationEventCorpus.md) really is the saving in the stated model. It was zero for every one of those 1,056 external rows.

[OCDeltaStudy](../Experiments/OCDeltaStudy.lean) records the contrasting result on large raw blocks in [OCDelta](Data/OCDelta.csv). With four 4,000-byte blocks and delivery width 4,004, each sufficient-credit case skips 5,984 requests. Joining packets can eliminate that opportunity by making the large output terminal or by incorporating it into a replacement. Do not infer a general benefit on ordinary text. Reproduce with `lake exe CompactReaderStudy OCDelta | cmp - Research/Data/OCDelta.csv`.

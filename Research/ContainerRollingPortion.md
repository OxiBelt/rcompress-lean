# Extract the exact new portion and prepare the next queue

[ExactPortion](../RCompress/Formats/Container/Rolling/ExactPortion.lean) obtains the old origin from the still-accessible tape. Compute the new origin before mutation and gather through the larger of that boundary and the target claim. The queue supplies any earlier bytes. Pass the committed result to the [preview operation](ContainerRollingPreview.md) when necessary. Successful release makes the remaining queue valid for the next drain.

Never install a speculative queue after the preview has failed. [OEServeStudy](../Experiments/OEServeStudy.lean) compares the proposed portion and residual against the independent logical buffer on open and terminal inputs in [OEServe](Data/OEServe.csv). The raw counts of requested bytes include probes that a production policy might reject earlier. Reproduce with `lake exe ChannelClaimStudy OEServe | cmp - Research/Data/OEServe.csv`.

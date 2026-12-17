# Execute a scheduled keep-decoder continuation

[KeepDelivery](../RCompress/Formats/Container/Rolling/KeepDelivery.lean) applies the same two preconditions as the original channel. Its outstanding demand must fit the absolute limit and the proposed cumulative claim must fit that limit. The incoming packet may finish an instruction or expose only its first literals. An accepted step charges exactly the requested byte count.

The state relation is preserved at the smaller remaining budget because the increase in cumulative claims is exactly the debit. [OEStepStudy](../Experiments/OEStepStudy.lean) compares both readers through empty continuations, split insertions and a payload larger than the window in [OEStep](Data/OEStep.csv). Reproduce with `lake exe ChannelClaimStudy OEStep | cmp - Research/Data/OEStep.csv`.

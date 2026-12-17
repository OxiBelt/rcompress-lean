# Link a scheduled channel to the original full-history cursor

[ScheduledChannel](../RCompress/Formats/Container/Rolling/ScheduledChannel.lean) stores a settings record, scheduled flow, cumulative claimed count and overflow queue. When a stream starts, fix its absolute output allowance at the remaining archive budget. After each delivery it equals remaining budget plus the channel's cumulative claims. This avoids a changing capacity schedule and preserves the reference credit check.

The proof relates the scheduled cursor directly to the full-history parser. No reference cursor or prefix is stored in the executable state. [OEPipeStudy](../Experiments/OEPipeStudy.lean) verifies ranges at cuts through stored prefixes, including data beyond the copy window in [OEPipe](Data/OEPipe.csv). Reproduce with `lake exe ChannelClaimStudy OEPipe | cmp - Research/Data/OEPipe.csv`.

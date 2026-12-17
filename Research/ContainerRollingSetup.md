# Retain the right decoder across resource transitions

[ResolveChannel](../RCompress/Formats/Container/Rolling/ResolveChannel.lean) represents a current channel with one extra bit identifying a preceding repeat chunk. A keep operation inherits both reader and credit policy. A repeat can continue only from a preceding repeat. A fresh ordinary or shared stream requires closure of the previous channel and starts with the then-current archive allowance.

The immutable source assembly and all configured reference restrictions are unchanged. [OEStartStudy](../Experiments/OEStartStudy.lean) crosses present, absent and closed channels with ordinary, repeat and metadata roles and a missing pointer control in [OEStart](Data/OEStart.csv). Reproduce with `lake exe ChannelClaimStudy OEStart | cmp - Research/Data/OEStart.csv`.

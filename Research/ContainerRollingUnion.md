# Count exactly the union of retained history and committed debt

[LiveUnion](../RCompress/Formats/Container/Rolling/LiveUnion.lean) obtains the overflow length directly from the link. With p produced, s claimed and u used cells, it equals max(0,p−u−s). The disjoint history suffix contributes u. The held ring capacity can exceed occupancy, but never more than twice occupancy in the given policies.

These are byte counts at channel boundaries. The whole archive can still retain decoded resources, directory entries, metadata, external dictionaries, pending compressed bits and private output during a call. A byte stored in a linked list also has representation overhead. [OESpaceStudy](../Experiments/OESpaceStudy.lean) compares full-prefix retention, the exact union and a separate history plus backlog representation in [OESpace](Data/OESpace.csv). Reproduce with `lake exe ChannelClaimStudy OESpace | cmp - Research/Data/OESpace.csv`.

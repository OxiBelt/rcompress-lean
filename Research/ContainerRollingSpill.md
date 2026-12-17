# Keep the union of pending output and live history

[SpillInterval](../RCompress/Formats/Container/Rolling/SpillInterval.lean) first issues the clipped interval from the [interval rule](ContainerRollingIntervals.md). The remaining queue stops exactly at the new oldest readable byte. Each stored value is therefore needed for future delivery, and none is also held in the live suffix.

If n−s is at most h, the history covers the whole unclaimed interval. Otherwise the queue holds exactly the difference. This proves a representation identity in bytes, with no assertion of information-theoretic incompressibility. [OECutStudy](../Experiments/OECutStudy.lean) counts the overlap avoided relative to storing the entire backlog separately in [OECut](Data/OECut.csv). Reproduce with `lake exe ChannelSpanStudy OECut | cmp - Research/Data/OECut.csv`.

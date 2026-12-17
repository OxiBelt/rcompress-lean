# Maintain one combined layout state

[ProfileState](../RCompress/Formats/Container/Profiles/ProfileState.lean) stores the declaration bit, the two finite order codes, one tolerant footer summary, one pad bit and one pending directory comparison. An interpretation picks the appropriate order code from the declaration bit and the chosen convention. The extended projection chooses strict or tolerant footer behavior. The single debt tracks the same outstanding directory comparisons as either extended reader.

[NKStateStudy](../Experiments/NKStateStudy.lean) includes physical and displaced directory layouts, complete and split resources, bad ordering and truncated input. [NKState](Data/NKState.csv) checks equality of each complete monitor state on all parsed prefixes. The state is not constant-size in general. Unmatched directory contents may grow with the file. Reproduce with `lake exe ProfileMonitorStudy NKState | cmp - Research/Data/NKState.csv`.

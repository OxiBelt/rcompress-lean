# Identify the last surviving payload prefix

[LatestSurvivor](../RCompress/Formats/Container/Profiles/LatestSurvivor.lean) proves the identity by induction. Once a projected controller is dead its remaining contribution to the prefix is zero. If the other survives, the joint path can continue, and if both survive the next increment is shared. The prefix length is bounded by the input chunk count.

[NKPeakStudy](../Experiments/NKPeakStudy.lean) holds bit two set while varying the remaining suffix in [NKPeak](Data/NKPeak.csv). This makes the main convention the extended one in every case. It demonstrates joint accounting without covering both orientations of that asymmetry. The later call study explicitly balances the flags. Reproduce with `lake exe ProfileArchiveStudy NKPeak | cmp - Research/Data/NKPeak.csv`.

# Exactly five kinds of layout answer

[PossibleProfiles](../RCompress/Formats/Container/Profiles/PossibleProfiles.lean) selects a convention from the file's declaration bit and the actual accepted shape. A valid compact layout admits both padding choices. A valid extended layout may admit only tolerant padding or both rules. The proof uses full file disjointness before simplifying the Boolean cases, so it does not assume that impossible flag combinations are unobservable.

[NKTagsStudy](../Experiments/NKTagsStudy.lean) covers all 256 flags and eight chunk lists in [NKTags](Data/NKTags.csv). Every invalid version fails. With version zero, 96 cases per convention accept under either padding choice and 32 per convention require tolerance. Another 256 do not pass either convention. Reproduce with `lake exe ProfileMonitorStudy NKTags | cmp - Research/Data/NKTags.csv`.

# The padding distinction costs one bit

[FinalBit](../RCompress/Formats/Container/Profiles/FinalBit.lean) uses a common empty resource occupying offsets five through eight. In one arrangement a one-byte padding chunk precedes the final four-byte footer. In the other it follows. The total file size is fourteen in both arrangements. Both tolerant tails retain the same footer and no echo. The strict answer differs. A bit suffices and the lower bound applies when no other position information supplements the tolerant monitor.

[NKFootStudy](../Experiments/NKFootStudy.lean) compares the full physical and tolerant inspections with both projections in [NKFoot](Data/NKFoot.csv). This distinguishes a property of actual valid-layout candidates from an artifact of arbitrary unreachable monitor values. Reproduce with `lake exe ProfileMonitorStudy NKFoot | cmp - Research/Data/NKFoot.csv`.

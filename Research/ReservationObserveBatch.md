# Complete packet observations

[ScheduledOutcome](../RCompress/Algorithms/Reservation/ScheduledOutcome.lean) maps each result to the same fault or to the output, retained byte sequence and remaining credit. It proves the [fused transition](ReservationDecodeBatch.md) has the same observation as the scalar reference. A successful packet also preserves the scheduled state invariant for a subsequent call. Equality of emitted bytes alone would be insufficient to justify resumption.

[NXFaultStudy](../Experiments/NXFaultStudy.lean) compares every component for a literal, a possibly invalid copy and another literal in [NXFault](Data/NXFault.csv). It finds 781 changes of layout on successful histories, retaining the same logical observations. Reproduce with `lake exe GrowthTransferStudy NXFault | cmp - Research/Data/NXFault.csv`.

# Exact logical edits and bounded reconstruction

[WorkBound](../RCompress/Formats/Zstd/Templates/Schedule/WorkBound.lean) relates the conceptual number of edits at each suffix to an easy sum of active widths. Evaluating the proof-oriented suffix counter can itself recompute work. Use the equal direct sum for instrumentation. The single array fold does not need that counter.

With N jobs and E active entries, charge E logical private writes plus 241 initializations per fresh ledger, N common updates and a forward reconstruction scan. This excludes literal scans, allocator effects and copying of shared arrays. The maximum selected log length does not bound all simultaneously allocated nodes. A persistent representation can create one mark per extension and share suffixes.

[KQWorkStudy](../KQWorkStudy.lean) reports the private-write counts and state bounds in [KQWork](Data/KQWork.csv). Reproduce with `lake exe KQWorkStudy | cmp - Research/Data/KQWork.csv`.

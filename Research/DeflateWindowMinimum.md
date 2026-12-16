# Prove exact byte selection in the literal portfolio

[WindowMinimum](../RCompress/Formats/Deflate/Coupled/WindowMinimum.lean) lifts a minimum of scalar prices to a theorem about
actual wire lengths. The endpoint theorem lets one candidate
represent all admitted windows. On a miss the eligibility
equivalence rules out every window. The remaining programs
have unconditional spelling proofs.

The exact oracle in [KNTotalStudy](../KNTotalStudy.lean) enumerates all admitted windows
and materializes their arrays plus stored and fixed output.
It compares their minimum length with both tie policies.
Results in [KNTotal](Data/KNTotal.csv) include empty inputs. Enumeration can require
242 candidate writes even on the empty source. The selected
algorithm still writes only its winner.

The comparison excludes match parses, alternative dynamic
trees, multi-block cuts and wrappers with varying metadata.
Preserve that restriction in any use of the oracle. Reproduce with `lake exe KNTotalStudy | cmp - Research/Data/KNTotal.csv`.

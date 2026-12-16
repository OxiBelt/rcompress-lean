# Induction for the shared and private tickets

[PriceInduction](../RCompress/Formats/Zstd/Templates/Schedule/PriceInduction.lean) processes the jobs backwards. The suffix invariant establishes that the new tickets have genuine logs. For any competing path, inversion exposes either a plain step or a permitted coded action. The suffix bound and the appropriate one-step inequality cover each case. Recursing on a shorter job list proves termination.

This reference uses an abstract state function. It is an oracle for the later indexed implementation, with no assumption that closures or random list access are constant-time.

[KQUpperStudy](../KQUpperStudy.lean) reports baseline cost, common savings, mark count and the largest predecessor credit in [KQUpper](Data/KQUpper.csv). Reproduce with `lake exe KQUpperStudy | cmp - Research/Data/KQUpper.csv`.

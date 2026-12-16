# One reverse problem serves every exit

[PriceSymmetry](../RCompress/Formats/Zstd/Templates/Schedule/Robust/PriceSymmetry.lean) applies the path identity to a minimizer, giving one inequality. Reversing again gives the other. This works for arbitrary finite jobs, including empty candidate sets, unprofitable offers and zero-length schedules.

Hold s fixed and form K from the reversed job list followed by the probe of s. All T(s,J,t) are recoverable from one optimizer profile on K. The additive credits differ by state, so comparing raw reverse prices alone would be unsound.

[KRSymStudy](../KRSymStudy.lean) varies both endpoints and the number of jobs in [KRSym](Data/KRSym.csv). Reproduce with `lake exe KRSymStudy | cmp - Research/Data/KRSym.csv`.

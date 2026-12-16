# One reverse credit per possible exit

[ExitBenefits](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ExitBenefits.lean) subtracts the reverse prices using the same source and probe. The fixed terminal offset cancels by symmetry. Thus 0 ≤ F(t) ≤ H(t). Every route with price n and exit e satisfies V(s,J)+H(e) ≤ n+F(e).

If F(t)>0, paying the toll from a different exit would imply that the prefix itself cost less than V(s,J). This is impossible. Hence the recovered route reaches t at cost V(s,J)+H(t)−F(t). That formula provides an exact price for a potentially beneficial change, with a witness ready for emission.

[KRBenefitStudy](../KRBenefitStudy.lean) compares reverse credits, direct terminal quotes and reconstructed exits in [KRBenefit](Data/KRBenefit.csv). Reproduce with `lake exe KRBenefitStudy | cmp - Research/Data/KRBenefit.csv`.

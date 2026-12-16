# Compile a scalar delta to a mask

[MaskCriterion](../RCompress/Formats/Brotli/Scalars/MaskCriterion.lean) dispatches by modulus, with a signed admissibility check before discarding high bits. At the two largest widths an admissible delta has only one possible parameter. A wider congruence preserves all the lower bits used by narrower ones.

This permits one unsigned comparison with the gap endpoints, one key extraction and a small choice of row. [LTRuleStudy](../LTRuleStudy.lean) enumerates all 2,097,152 deltas in the widest ring, retaining the rejected region in [LTRule](Data/LTRule.csv). Reproduce with `lake exe LTRuleStudy | cmp - Research/Data/LTRule.csv`.

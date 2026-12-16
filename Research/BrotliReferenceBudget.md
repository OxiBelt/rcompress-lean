# Test a combined bit budget before writing

[ExactPrice](../RCompress/Formats/Brotli/Reference/ExactPrice.lean) subtracts one header bit for an ordinary address and fourteen for a wide one, guarding each subtraction with a minimum feasible charge. The broad extended envelope is used only on addresses above 536,871,000. Its low-budget slack cannot make the answer spuriously positive there.

A dictionary search may stop at the first matching address in increasing order when the base length and requested output are fixed. It may also prune a suffix once the price exceeds a known budget. Varying command lengths calls for separate accounting.

[LUBudgetStudy](../LUBudgetStudy.lean) records the checks in [LUBudget](Data/LUBudget.csv). Reproduce with `lake exe LUBudgetStudy | cmp - Research/Data/LUBudget.csv`.

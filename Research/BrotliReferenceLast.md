# Two full recipe banks at the same minimum charge

[FinalOperation](../RCompress/Formats/Brotli/Reference/FinalOperation.lean) assigns the reserved empty affix at each end. OmitLast1 at the final rank removes one byte from the chosen four-byte source. The alternative bank leaves every byte untouched. Neither action requires the shift parameter section.

The cost argument depends on grammar-level operation choice. Using a shift as the distinguishing action would require additional parameter storage, even if only the last operation shifts. The choice here isolates the least possible price of making the final output different.

[LVRecipeStudy](../LVRecipeStudy.lean) records the checks in [LVRecipe](Data/LVRecipe.csv). Reproduce with `lake exe LVRecipeStudy | cmp - Research/Data/LVRecipe.csv`.

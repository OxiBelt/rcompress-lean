# Every route realizes its exact body cost

[RenderPath](../RCompress/Formats/Zstd/Templates/Schedule/RenderPath.lean) inverts one route step. A plain step cannot have a head mark at the current countdown because every suffix mark is strictly smaller. A coded step consumes its matching mark. In each case compose the individual block transfer with the induction hypothesis on the new history.

The conclusion includes the final decoder state existentially and charges each physical block exactly once. It applies to legal suboptimal paths too, so it can serve as an independent replay test for new policies.

[KQRenderStudy](../KQRenderStudy.lean) compares the reconstructed output, actual length and baseline in [KQRender](Data/KQRender.csv). Reproduce with `lake exe KQRenderStudy | cmp - Research/Data/KQRender.csv`.

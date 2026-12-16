# One installation realizes the entire horizon gap

[SpacedOptimum](../RCompress/Formats/Zstd/Templates/Schedule/SpacedOptimum.lean) marks only the last chunk in every batch and keeps origin 240 across all spacers. The first use incurs fourteen bytes. Every use, including that first one before the surcharge, costs 27 bytes. Spacers cost 41. This gives an explicit route of price (k+1)(41h+27)+14.

The universal additive bound rules out anything cheaper, because the local policy pays (k+1)(41h+41). Thus the construction proves both optimality and saturation. An upper-bound experiment alone could not exclude a better global competitor.

[KQSpacedStudy](../KQSpacedStudy.lean) compares the exact solver and the bounded planner, including their mark counts, in [KQSpaced](Data/KQSpaced.csv). Reproduce with `lake exe KQSpacedStudy | cmp - Research/Data/KQSpaced.csv`.

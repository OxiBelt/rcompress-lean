# Four interchangeable inverse algorithms

[MatchCampaign](../RCompress/Formats/Brotli/Scalars/MatchCampaign.lean) exposes prediction with one replay, comparison of prepared summaries, a synchronized serial scan and a balanced constraint tree. A branch may choose any of them without changing the match set.

[LTBriefStudy](../LTBriefStudy.lean) keeps each source pattern, mode and target perturbation separate in [LTBrief](Data/LTBrief.csv). The five word families exercise ASCII, two-byte and four-byte runs with short tails, inert bytes and mixed widths. The all-groups ASCII success requires all 31 comparisons, while the early failure avoids 30. Prepared summaries trade storage for repeated use. Tree depth matters only if independent work is actually available. Preserve those axes separately when choosing a workload policy. Reproduce with `lake exe LTBriefStudy | cmp - Research/Data/LTBrief.csv`.

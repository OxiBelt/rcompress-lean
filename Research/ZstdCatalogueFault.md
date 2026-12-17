# Avoid repeated policy work on validated hits

[FailureSummary](../RCompress/Formats/Zstd/Catalogue/FailureSummary.lean) proves the exact result against the existing diagnostic chooser. On a hit the admission invariant supplies both authorization and label agreement. A zero miss without a default implicitly selects the empty dictionary. For a named miss, consult the policy before choosing an error. An assignment without a local source can be acknowledged and still missing.

[NHFaultStudy](../Experiments/NHFaultStudy.lean) counts permission decisions after lookup in [NHFault](Data/NHFault.csv). A decision may be only a few comparisons or may call the external assignment function for a reserved ID. This schedule can spend a tree query on a request that a policy-first path would reject immediately. Neither order uniformly minimizes all work. Reproduce with `lake exe CatalogueStreamStudy NHFault | cmp - Research/Data/NHFault.csv`.

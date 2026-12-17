# Choosing period and order by exact byte cost

[PageSelection](../RCompress/Formats/Brotli/Snapshots/Pages/PageSelection.lean) computes the rank stream for each of three orders and scores each allowed period. The extra candidate of period zero uses the unpaged label price. All candidates share the same representative cost, so removing it from the minimization changes no decision.

The guarantee is restricted to retained bytes over this menu. Other permutations and workload objectives are outside its scope. Its reference evaluator can rebuild page slices per candidate and perform linear searches for labels. Charge this setup separately for short-lived dictionaries.

[MLBuildStudy](../Experiments/MLBuildStudy.lean) compares the analytic result with the physical arrays for eight positive periods, adding the table cost back into the comparison. The full 2,048-cap result in [MLBuild](Data/MLBuild.csv) is 1,935 bytes. At cap eight all rows preferred the unpaged option. Reproduce with `lake exe LabelMenuStudy MLBuild | cmp - Research/Data/MLBuild.csv`.

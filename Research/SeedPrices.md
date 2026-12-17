# Locate the exact cost crossover for temporary padding

[InitialPrices](../RCompress/Algorithms/Seeds/InitialPrices.lean) counts one unit per logical byte written. Replication, extraction and concatenation materialize their whole results, an identity returns its existing owner and a scalar put writes one slot. The model assumes an existing source and excludes reads, indexing, owner lifetime, growth and implementation overhead. The bill theorem relates all terms to operation extents.

The scalar cost is w+min(w,n). Below capacity the two-stage alternative builds the gap and then a w-byte concatenation, costing 2w−n. The short-history penalty is real in this model. At equality the source is reusable. Above capacity a single suffix costs w. Computing by destination index costs w except for reuse at equality. It strictly improves on scalar initialization whenever at least one live byte exists. At zero capacity all costs vanish.

[NEBudgetStudy](../Experiments/NEBudgetStudy.lean) checks both sides of the threshold through 8 MiB in [NEBudget](Data/NEBudget.csv). A platform with cheap zeroed pages, in-place extension, or expensive indexed loops needs separate costs and measurement. Keep both candidates for the later implementation study. Reproduce with `lake exe SeedStartStudy NEBudget | cmp - Research/Data/NEBudget.csv`.

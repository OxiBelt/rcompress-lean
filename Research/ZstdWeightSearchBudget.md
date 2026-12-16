# Why exhaustive emission is a specification tool

[SearchCardinality](../RCompress/Formats/Zstd/Huffman/Alternating/SearchCardinality.lean) bounds the branch factor by the largest remaining mass plus two. Induction combines the bound for each subtree, even when a zero consumes a slot without reducing mass. The uniform limit 66^12 is loose. The count recurrence makes the practical issue much clearer.

Do not materialize a twelve-slot catalogue to benchmark a writer. It would include over 192 billion times the number of raw two-slot entries. A proof of finiteness supplies a reference minimization problem. An executable alternative needs a smaller complete cover, a justified approximation or an explicit search cap.

[KMBudgetStudy](../KMBudgetStudy.lean) records the exact row sizes, coarse bounds and floor ratios in [KMBudget](Data/KMBudget.csv). Reproduce with `lake exe KMBudgetStudy | cmp - Research/Data/KMBudget.csv`.

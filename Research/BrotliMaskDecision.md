# A minimax decision on whether to index

[ActivationRule](../RCompress/Formats/Shared/Masks/ActivationRule.lean) treats one predicate test as a unit. Let x be the repeated tests that grouping removes and t the extra cost of indexing after common work. Direct inspection has regret max(0,x−t), and grouped inspection has regret max(0,t−x). On an interval [L,H] the worst cases are H and L respectively. Choose the smaller upper loss, keeping direct inspection on a tie.

This minimax theorem uses an adversary free to choose any integer in the interval. The actual saving is proved to lie there. The guarantee extends to real inputs under the specified additive charge, with no assumption that every value arises for a fixed dictionary. The forecast and membership work is common to these two branches. Price it separately against bypassing selection altogether. Storage, latency and throughput remain separate axes.

[MHSelectStudy](../Experiments/MHSelectStudy.lean) enumerates both bills at every integer saving, recomputes their regrets independently and checks dispatch against the filtered plan in [MHSelect](Data/MHSelect.csv). The charge is a model parameter. There is no calibrated hardware threshold. Reproduce with `lake exe SharedReuseStudy MHSelect | cmp - Research/Data/MHSelect.csv`.

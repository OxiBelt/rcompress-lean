# Commute token guards with proposal generation

Let a suffix row pass if every token in its path passes. A proposal
passes exactly if its newly prepended edge and the suffix both do.
[PriceGate](../RCompress/Algorithms/Waves/PriceGate.lean) uses this factorization at a single coding transition and then
distributes it over the list of offers, the list of suffix rows and
the list of graph edges. Neither state-independent prices nor a
single offer per state are required. No sorting or duplicate removal
happens during this step.

[JGatedStudy](../JGatedStudy.lean) supplies the original suffix table, thins it by support and
compares the full ordered lists at each position on an eleven-byte
source with two bytes of preset history. It observes 27 excluded
proposals over the three codebooks. Reproduce [JGated](Data/JGated.csv) with `lake exe JGatedStudy | cmp - Research/Data/JGated.csv`.

The identity by itself only covers the unpruned expansion. In the
recurrence the input rows have already passed through dominance
tests. An implementation can check only new tokens if membership of
every suffix row follows by construction. Keeping and rescanning all
suffix tokens would defeat this purpose.

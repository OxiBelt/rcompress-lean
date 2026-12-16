# Reconstruct the exact global order

## A reconstruction independent of table iteration

Read the original proposals in reverse input order and
ask each relevant bucket whether the exact source
position survived. The [table projection theorem](WavePreferenceTable.md)
identifies membership. The indexed input has no
duplicate positions, and the result must be a subsequence
of this traversal. [PreferenceRestore](../RCompress/Algorithms/Waves/PreferenceRestore.lean) proves these properties uniquely
determine the ordered list.

Only a natural-number comparison is needed within the
bucket in this pass. No equality on the payload or
token trace is required. An implementation must retain
the input or an equivalent sequence of stable references
until this pass finishes.

## Failed shortcut

[HStableStudy](../HStableStudy.lean) also checks a wrong variant using membership
of the original value alone. Concatenating three copies
of an input makes every retained value visible three
times. For 192 positions this produces 33 outputs
instead of 11, independent of bucket modulus. Reproduce
[HStable](Data/HStable.csv) with `lake exe HStableStudy | cmp - Research/Data/HStable.csv`. Changing the key cannot solve the
loss of occurrence identity.

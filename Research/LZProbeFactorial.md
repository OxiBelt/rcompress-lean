# Count the factorial search without duplicates

Every head has exactly (n−1)! tails. Tails from different heads
give distinct lists. Induction and a constant-length concatenation
lemma yield the full count in [ProbeFactorial](../RCompress/Algorithms/Waves/ProbeFactorial.lean). A list of repeated keys
could give duplicate permutations, which is why uniqueness uses
the no-repeat hypothesis.

[JVolumeStudy](../JVolumeStudy.lean) checks the closed count against actual list sizes through
eight edges. Larger rows in [JVolume](Data/JVolume.csv) use the proven formula and
are explicitly marked unchecked for materialization. The key
count is the sum of order lengths. It excludes container overhead,
copied input samples and any lifted tree objects. Reproduce the
table with `lake exe JVolumeStudy | cmp - Research/Data/JVolume.csv`.

This construction is useful for small exact references. A future
solver should avoid factorial storage when many edges share a
suffix. The next reduction will retain results for a remaining
key set without retaining every prefix leading to it.

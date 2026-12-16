# Meet the exact issue floor at any positive width

Let z count the initial direct issues required by all copies and
the initial seed choice. After allocating the first useful issue
there are c potential gaps before further copies. The construction
has z = 9k+1+c and m leftover literal bytes, with N = z+m.
For an all-literal preset run take z = 1 and m = 69.

The [placement charge](DeflateLearnedRunSpread.md) is
z + ⌊max(0,m−c(w−1))/w⌋. Given a feasible budget j, the start
constraint gives z ≤ j, using a nonempty source for the exceptional
literal case. The lane constraint bounds the residual quotient
by j−z. [LearnedRunMinimum](../RCompress/Formats/Deflate/Learned/LearnedRunMinimum.lean) proves that arithmetic implication, then uses
legality and the physical lower bound to obtain equality at
[the minimum](DeflateLearnedRunFloor.md).

[JLongMinimumStudy](../JLongMinimumStudy.lean) checks both placements on the entire width sweep.
Reproduce [JLongMinimum](Data/JLongMinimum.csv) with `lake exe JLongMinimumStudy | cmp - Research/Data/JLongMinimum.csv`. The proof covers all positive
natural widths even though the executable sweep is finite.

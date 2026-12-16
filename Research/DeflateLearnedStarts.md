# Count the active near-band starts

The [extreme distance book](DeflateDistanceWitness.md) realizes
an increasing sequence of fees at selected starts. Count its
listed distances below w. The count changes only when a listed
distance crosses that strict boundary. The slot formula is
constant within the band containing w−1.

[LearnedStarts](../RCompress/Formats/Deflate/Learned/LearnedStarts.lean) checks the count at both endpoints of every relevant band
and proves monotonicity of filtering by w. The endpoints squeeze
every interior value to the same number. A separate width-one
case avoids assigning a distance symbol to zero.

[JStartsStudy](../JStartsStudy.lean) evaluates the count and the formula at every width covered
by the maximum 32 KiB saturated history. Reproduce [JStarts](Data/JStarts.csv) with
`lake exe JStartsStudy | cmp - Research/Data/JStarts.csv`. Only the widths where the count changes are printed.
The constant-band proof is independent of the executable sweep.

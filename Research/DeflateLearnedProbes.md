# Test suffix occupancy before probing a fee

When every suffix row at length n is empty, the price of every
copy with that length is immaterial. [LearnedProbes](../RCompress/Formats/Deflate/Learned/LearnedProbes.lean) tests one occupancy
bit before reading a price. The implementation requires a precise
answer at the queried age. A false negative can lose a solution.
The proof also shows that a nonempty suffix pays for at least
one potential label visit.

The cost study isolates the metadata benefit by supplying hints
from the independently built table. It does not count those
dereferences as a production shortcut. The next step is a rolling
bitmap. [JProbeStudy](../JProbeStudy.lean) checks generated lists and costs over the same
workloads as [early pricing](DeflateLearnedWork.md). Reproduce
[JProbe](Data/JProbe.csv) with `lake exe JProbeStudy | cmp - Research/Data/JProbe.csv`.

The empty book accounts for 2,226 of 3,226 avoided price probes.
For the dense one the price and pointer counts are unchanged.
Both versions produce the same 4,519 offers in total. The choice
should depend on the rate of empty suffixes and on the cost of
maintaining and reading the bitmap.

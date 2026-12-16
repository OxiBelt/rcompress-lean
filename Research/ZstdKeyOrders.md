# All byte-plane permutations

## An exact control with no heuristic ordering

[KeyOrders](../RCompress/Formats/Zstd/Joint/KeyOrders.lean) chooses a remaining plane and recursively generates
the rest after deleting that occurrence. Its proof is
parametric over the list length. For the five byte planes
the kernel confirms 120 schedules. Every one gives the
same [scalar-equivalent answer](ZstdKeySelect.md).

[ZOrdersStudy](../ZOrdersStudy.lean) independently checks the distinct count and runs
each order on seven queries against four row shapes. It
includes empty and all-identical rows, keys distinguished
by a single byte, and a mixed example. The 32-key control
has 260 through 720 total candidate reads according to
plane order. Reproduce [ZOrders](Data/ZOrders.csv) with `lake exe ZOrdersStudy | cmp - Research/Data/ZOrders.csv`.

Enumeration is factorial in a generalized number of planes.
Five makes an exact offline pass inexpensive at small
workload sizes. It is a quality oracle for selecting a
fixed order, with no allowance here for the cost of
performing the search in a live parser.

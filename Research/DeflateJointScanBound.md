# Work bounds for the length sweep

## Two costs scale differently

At a live position let D be the number of admitted match
intervals, H the largest upper endpoint and B the size of
the distance array. The [length index](DeflateJointEdgeScan.md)
has H+1 cells. All intervals have lower endpoint three, so
the cells below three contain no events. `insertions` in
[JointScanBound](../RCompress/Formats/Deflate/JointScanBound.lean) telescopes the number of visits over lengths H down
through three and proves the exact value D.

Every sweep step examines B distance positions and can emit
at most one copy per cell. `proposals` bounds total edges by
1+max(H−2,0)B. This gives O(D+H+max(H−2,0)B) logical
preparation and emission work on top of match discovery,
assuming fixed-width address and charge operations.
The implementation allocates an array for the activations,
linked lists of D distances and the B live representatives.
Emitted candidates and successor labels are additional.
A producer integrated with the parser can consume them by
length instead of retaining the full edge list.

## Accounting grid

[FScanBoundStudy](../FScanBoundStudy.lean) checks four inputs at four widths and three depths.
Across 48 settings the length indices use 96,612 slots,
12,432 activations and 305,214 per-length price positions.
141,012 positions emit copies. The original spans contain
298,236 individual copy options. A separate span comparison
model makes 22,334 directional tests on the same intervals.
The grid includes literal-only positions with H=0. Reproduce
[FScanBound](Data/FScanBound.csv) with `lake exe FScanBoundStudy | cmp - Research/Data/FScanBound.csv`. Neither discovery nor setup has uniform
unit cost across the alternative implementations.

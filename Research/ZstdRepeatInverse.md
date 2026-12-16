# A closed inverse for each repeat operation

## Substitute before the repeat triple is known

For a fixed actual distance d and outgoing requirements
(F,S,T), check that F allows d. If this fails every update
is impossible. Otherwise the table gives the [incoming
requirements](ZstdRepeatRequirement.md), using * for a
free coordinate.

| Mode | Requirement | Extra condition |
| --- | --- | --- |
| Explicit push | (S,T,*) | d positive |
| Keep first | (d,S,T) | none |
| Swap | (S,d,T) | none |
| Rotate | (S,T,d) | none |
| Predecessor insertion | (d+1,T,*) | d positive and S admits d+1 |

[RepeatInverse](../RCompress/Formats/Zstd/Reverse/RepeatInverse.lean) verifies both directions by substitution, including
duplicated slot values. The predecessor condition follows
because the outgoing second slot is the previous first.
Every branch has constant field cost. A union of several
offset choices can require a list of such records. The
single-record result is per fixed operation.

## Check each branch

[YInverseStudy](../YInverseStudy.lean) uses four requested distances, 125 patterns and
125 concrete histories for every operation. All 312,500
comparisons agree. For predecessor insertion 450 of the
500 input patterns and distances are impossible. The
overlap column counts accepted tuples with two or more
equal slot values. Reproduce [YInverse](Data/YInverse.csv) with `lake exe YInverseStudy | cmp - Research/Data/YInverse.csv`. These
synthetic rates test edge cases and do not estimate
actual repeat hit frequency.

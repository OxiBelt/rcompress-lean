# Replace a partial order by two conditional comparisons

Use the three [placement costs](ContainerPlacementCosts.md).
Minimize all three. A strict dominator is no larger on any
coordinate and strictly smaller on at least one. Two positions
with equal scores must both survive unless a third point
dominates them. Write F, Q, R for file bytes, queue bytes
and directory completion.

[TradeOrder](../RCompress/Formats/Container/TradeOrder.lean)
uses the directional hypothesis R(a)+F(b) ≤ R(b)+F(a).
In physical order, this follows from the varint width bound.
The following conclusions also apply to any other ordered
points satisfying the inequality.

1. To detect dominance by a of b, require Q(a) ≤ Q(b) and
   compare (F,Q,R) lexicographically. If the first coordinate
   is smaller then the third cannot be larger. On equal first
   coordinates use the remaining two tests to detect strictness.
2. Additionally suppose Q(a) ≤ Q(b). To detect dominance by b
   of a, compare (Q,R,F) lexicographically. A larger queue
   disqualifies b. At equal queue, a better completion implies
   no greater file cost in this direction.

Swapping F and R reverses the directional premise and preserves
the underlying dominance relation. This allows reuse of the
same algorithm on opposite parts of the list. No scalar
weights or preference between objectives are introduced.

## Selection primitives and limits

`cheaper_add` shows that keeping one lexicographic minimum
preserves the existence of a strictly smaller key. The empty
minimum is explicitly represented. Keep the representative
only for comparison. Do not collapse equal-cost input rows.
All comparisons here have a constant number of field operations.
Their direction and the queue condition are essential. The
kernel checks a pair with costs (1,4,1) and (2,3,2) for which
a smaller first coordinate masks a worse queue.

[TLexStudy](../TLexStudy.lean) enumerates the cubic grids
through eight values per coordinate. In the largest grid it
checks 142,080 pairs satisfying the directional condition,
79,920 of them also satisfying the queue condition. Omitting
the first queue test gave 12,936 wrong answers. The correct
tests preserved all 512 self ties. Replay
[the table](Data/TLex.csv) with
`lake exe TLexStudy | cmp - Research/Data/TLex.csv`.

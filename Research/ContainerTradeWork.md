# A linear comparison budget with matching inputs

This account covers the [two scans](ContainerTradeDuality.md)
after constructing and partitioning a list of K admissible
candidates. It counts two different primitives.

- A head test checks whether the next external candidate's
  queue cost fits the current target. The failing head test
  counts, but testing for an empty list is outside the metric.
- A score slot allows one fixed-size lexicographic comparison.
  Charge one per admitted opponent and four per target for
  the two inserts and two queries. A vacant minimum or an
  earlier refusal can skip a charged comparison.

[TradeWork](../RCompress/Formats/Container/TradeWork.lean)
follows the recursive algorithm. With n targets and m
external candidates each successful head test shortens the
remaining list by one. A target has at most one unsuccessful
head test. If all opponents are consumed, at least one
target exhausts the list without a failed probe. Otherwise
the successful count is at most m−1. With natural subtraction
this gives at most n+m−1 head tests per direction. Over both
directions there are at most 2(K−1) head tests, K admitted
opponents and 5K comparison slots.

## Attainment and limits

For any two positive side lengths, use low queue values
throughout each side except for the last entry, where the
queue is one. Set both other costs to zero. Before the
last target, the final opponent is blocked in each direction.
The last target consumes it. The theorem `sharp` establishes
equality for the billed primitives and `admissible` proves
the required order conditions for all such inputs. The
example is a family of score records, with no claim that
actual archive files realize every such list.

Beyond the count model, a direct implementation also has to
classify and reverse the two sides, scan flags and construct
the output. The Lean recursion carries a stack proportional
to the target count. A two-pass implementation can record
the forward decision flags and evaluate the second minimum
in reverse order. No branch latency, machine instruction
count or cache behavior is inferred.

## Replay

[TWorkStudy](../TWorkStudy.lean) checks 64 pairs of side
lengths with 25 stride combinations each and a separate
attainment witness. Two lists of length 256 have at most
1,022 head tests and 2,560 charged score slots. An explicit
full Cartesian comparison would include 262,144 ordered
pairs. Short-circuiting can reduce the work of that separate
oracle. Replay [the table](Data/TWork.csv) with
`lake exe TWorkStudy | cmp - Research/Data/TWork.csv`.

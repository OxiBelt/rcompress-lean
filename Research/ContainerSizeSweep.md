# The least self-consistent size from threshold events

An inserted directory changes later addresses.
The updated addresses can increase its own byte
length. Rather than repeatedly rebuilding the
directory, [DirectorySweep](../RCompress/Formats/Container/DirectorySweep.lean) isolates the general fixed-point
problem.

For a monotone charge f, base b and multiset of
thresholds T, the price at proposed size x is

    f(b + number of t in T with t ≤ x).

Sort the thresholds in increasing order. Start with
charge f(b). If the next threshold is reached,
increment b and continue. Otherwise stop immediately.
The induction shows that a paid event is unavoidable
at any solution. The first unpaid event also excludes
every later one. This gives a fixed point no larger
than any y whose price is at most y. The traversal
terminates by consuming the finite list.

If there are m events and a of them fire at the
answer, the sweep makes exactly min(m,a+1) threshold
tests. This excludes sorting and event generation.
Multiplicity matters. Equal thresholds each stand
for a separate increment.

## Why three shortcuts fail

For a framed payload take f(b) to be b plus the
number of bytes of its own varint. At base one a
single threshold three permits fixed points two
and three. Return the smaller. With thresholds
[3,2], early exit in input order returns two,
whose price is three. The true least solution is
four. At base 127 the framed size jumps from
128 to 130 on a single increment. Thresholds
128 and 130 ultimately require 131. An update
rule assuming unit growth of the whole price
would miss a crossing.

[DFlowStudy](../DFlowStudy.lean) enumerates event vectors through five
events at nine bases. The sorted result always
matches the first exhaustive root. It measures
745,719 threshold tests over 176,472 vectors,
with 30,957 multiple-root cases and 129,000
incorrect answers for the unsorted shortcut.

Replay [DFlow](Data/DFlow.csv) with `lake exe DFlowStudy | cmp - Research/Data/DFlow.csv`.

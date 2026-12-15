# At most six rows for a fixed long-command count

Fix the count t of code 18. Consider all enabled
DEFLATE width commands for a run of n widths w.
The case n = 0 is included. [RepeatLane](../RCompress/Spec/RepeatLane.lean)
adds direct commands and one variable repeat type
to a fixed base. The fixed commands can cover an
interval. Subtract its upper and lower endpoints
from n to obtain the need and room in the [single
formula](DeflateCountLine.md). Check the full resulting
count description, including the lower endpoint of
the fixed base. Truncated subtraction alone cannot
establish feasibility.

## Rows to try

Always include the no-17 row. Vary direct count and
16. If there is no previous matching width and t is
zero, a nonempty solution on this row must begin
with a direct symbol. Reserve it. The formula then
handles the rest.

Only zeros with 17 enabled need more rows. Apply the
[bulk exchange](DeflateRepeatExchange.md).

- If 16 is absent or three short zeros cost at most
  five repeats of the previous value, keep r from zero
  through four. Reserve one 17 to start the run and
  vary the remaining 17s and direct commands.
- Otherwise keep the number of 17s at one, two or three.
  They supply a starting value. Vary 16s and direct
  commands.

[RepeatLaneCost](../RCompress/Cost/RepeatLaneCost.lean)
proves that fixed cost plus the variable price agrees
with the original bill on every feasible solution.
[RunLines](../RCompress/Algorithms/RunLines.lean)
represents each reduced count tuple on at least one
row. [FixedLong](../RCompress/Cost/FixedLong.lean)
proves that the best validated proposal is minimum
over all assignments at the given t and that failure
means infeasibility. The maximum is six constant-size
formula evaluations or just one for a positive width.

## Can a fixed row be dropped?

[SixRows](../RCompress/Experiments/SixRows.lean)
checks complete metadata with fields
[3,5,0,6,1,2,4,6]. For fresh zero runs with t = 0
all six proposals are distinct and feasible at n = 34.
At n = 1 the no-17 row alone wins. At n = 10+6j
for j = 0 through 4, the winner uses j repeats and
one 17. Each of the six prescribed rows is thus needed
at some length for this single alphabet. This does not
exclude data-dependent cuts or a different algorithm
with fewer rows.

## Tests and operations

`lake exe DZSmallStudy` enumerates lengths through
36, support and price choices 0 through 7 for the
three short commands, and both fresh and seeded runs.
For width zero test t in 0, 1 and 2. For positive
width three take t zero. Code 18 itself has price
four before extras.

The [table](Data/DZSmall.csv) records 151,552 problems.
There were 114,494 feasible minima. Exhaustive counting
gave 11,396,954 feasible tuples, compared with 306,800
validated proposals. In 19,228 cases six proposals
survived. All minima and failures agreed. This comparison
charges accepted proposals. It excludes the cost of
forming the candidate rows and filtering invalid ones.

A port can retain the single best tuple during evaluation.
The variable repeat spans are six and ten. Direct and
repeat prices can be cached once per input alphabet.
At emission convert the winner into commands using the
[constructive expansion](DeflateRunCounts.md). Selection
is independent of run length in the arithmetic-operation
model. Explicit emission still takes one step per command.

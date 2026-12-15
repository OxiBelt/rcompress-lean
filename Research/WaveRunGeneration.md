# Division-free generation of operand runs

## Iterate with a remaining counter

The [minimal representation](WaveShortcutBands.md) gives an
arithmetic specification. To produce it in [RunGeneration](../RCompress/Algorithms/Waves/RunGeneration.lean), initialize
distance D to the original d and remaining length l to n.
While l > d and d ≤ c−D, emit (D,d), increase D by d and
decrease l by d. Emit (D,l) for a positive residual. Test
that D ≤ c before using unsigned subtraction in a bounded
implementation. This is guaranteed initially by admission
and inductively by the free-history comparison.

At index q the state has D=(q+1)d and l=n−qd. The two
continuation tests are equivalent to q being strictly below
the ramp count, so each step consumes exactly one head of
the remaining specification. `fold` quantifies over the
consumer and initial state. No associativity or order
independence is assumed. `units` and `length` count
callbacks and byte amounts, including length zero.

The loop uses a fixed number of counters besides the
consumer state. Its comparisons and arithmetic scale with
the number of runs. It can still make one call per byte.
A consumer that expands a run internally retains its own
byte work. The control recurrence contains no multiplication
or division, although the mathematical proof uses both.

## Controls

[WRunGenStudy](../WRunGenStudy.lean) checks 4,004 combinations. 3,549 small controls compare
both the run list and the byte operations. The remaining controls
pass counts directly to a two-counter consumer, including huge
natural lengths through 2¹²⁸+1 that are outside the wire formats.
There are 75,578 callbacks in total and at most 4,096 on the
chosen grid. Reproduce [WRunGen](Data/WRunGen.csv) with `lake exe WRunGenStudy | cmp - Research/Data/WRunGen.csv`.

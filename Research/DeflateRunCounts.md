# A count model for DEFLATE width runs

The [run solver](HeaderRuns.md) searches paths over a
width vector. A maximal run has a simpler exact model
with four counts. Work at one value w below 16. The
initial state is either fresh or already preceded by
the same width. The latter also models a continuation
after a command. At a genuine width change reset to
fresh by the earlier predecessor theorem.

Write d for direct commands, r for code 16, s for
code 17 and t for code 18. Each direct command emits
one width. The respective repeat intervals are [3,6],
[3,10] and [11,138]. Prices p are code lengths with
zero signifying an unavailable symbol. The extra bits
are charged separately.

[RunCensus](../RCompress/Spec/RunCensus.lean)
states the complete feasibility test for n positions.

- Require d+3r+3s+11t ≤ n ≤ d+6r+10s+138t.
- On a positive width forbid s and t.
- Every symbol with a positive count has positive price.
- In a fresh run with r positive, at least one of d, s
  and t must be positive.

The bit price is exactly

```text
d p(w) + r (p(16)+2) + s (p(17)+3) + t (p(18)+7)
```

[CommandCensus](../RCompress/Spec/CommandCensus.lean)
maps any legal plan into this set. Its proof includes
the first command and empty input. Order and extras
are unnecessary to determine the resulting cost.

## Reconstruction

[RunExpansion](../RCompress/Algorithms/RunExpansion.lean)
emits 18s, then 17s, direct values and finally 16s.
At each step subtract the minimum remaining length
including the current command from the residual n.
Use the lesser of that surplus and the command's
maximum extra value. The remaining interval is feasible.
This order always provides a previous value before
the first 16. [RunCensusExact](../RCompress/Spec/RunCensusExact.lean)
proves reconstruction with exactly the requested counts
and price. The logic applies for arbitrary n and arbitrary
nonnegative integer prices in the stated convention.

There are d+r+s+t steps, between ceil(n/138) and n
inclusive. A port can maintain these four remaining
counts and the residual length, emitting directly.
The reference materializes a command list. Changing
the ordering of commands can change compressed bytes
at equal price. Use a stable policy when reproducing
a particular writer's output.

## Independent checks

[ExpansionCount](../RCompress/Cost/ExpansionCount.lean)
enumerates exactly the attainable prices using a grid
of (n+1)(floor(n/3)+1)²(floor(n/11)+1) count tuples
before filtering. It is intended for small oracles.

`lake exe DZShapeStudy` generates every enabled command
sequence independently for lengths 0 through 14, both
initial states, two run values and all sixteen support
masks. It compares price sets and the DP minimum and
checks each reconstructed command against the remaining
widths. The [960 input problems](Data/DZShape.csv) gave
692 feasible cases, 4,284 count tuples and 3,290 distinct
prices summed over problems. Different tuples can have
the same price. The mask on a positive width can enable
17 or 18 in the table, but both remain unusable on that
run.

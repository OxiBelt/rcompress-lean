# The complete framed restart frontier

The [framed codec](ContainerRestartEnvelope.md)
has 100 caps and 128 positive depth limits. [TileMenu](../RCompress/Formats/Container/TileMenu.lean)
optimizes and compares all these profiles separately
for each input. Charge exact framed bits, the number
of rank blocks and the permitted maximum dependency
depth. Depth also bounds the planner's active
candidates. Actual longest run and tag bits are
reported separately. No hardware weights are used.

## Search

At a fixed cap, compute the greedy groups, their
common conditional bit price and the three widths.
For each allowed depth, add the tag width to the
two possible opening fees. The [queue planner](ContainerPreparedRestart.md)
returns an optimal cut list. Use its objective to
price the stream without emitting the rank payload.
`exact` identifies that cost with the actual writer.

Remove dominated rows within each cap before
comparing survivors. If a discarded row dominated
another, a locally nondominated row must also do
so. The proof uses strict descent in the sum of
the three coordinates. Equal coordinates remain
tied. `Pareto` compares against every legal
subdivision of the given greedy grouping. Other
objectives, such as actual longest run, can require
a different optimizer. `realized` ensures a
retained row yields the stated bit length and
round trip when the source extent fits the count
field.

## Results

[TMenuStudy](../TMenuStudy.lean) uses an 18-bit count and a 32-bit total
header. It verifies coverage of all 12,800 profiles
for each workload and serializes every final row.
The table gives the smallest number of bits and
one attaining policy for interpretation of the
frontier. The CSV retains all ties.

| Workload | Rows | Best at depth one | Fewest bits | Cap | Depth |
| --- | ---: | ---: | ---: | ---: | ---: |
| All padding | 22 | 362 | 307 | 6 | 87 |
| Visible resources | 1 | 368 | 368 | 88 | 1 |
| Striped | 4 | 464 | 461 | 25 | 27 |
| Rare resources | 15 | 392 | 352 | 8 | 73 |
| Variable | 4 | 384 | 384 | 69 | 1 |
| Near cap | 11 | 167 | 151 | 6 | 35 |

The all-padding size minimum requires 87 dependent
blocks. The independent alternative takes six
blocks and 55 more bits. On visible resources
the depth-one option dominates the other plans.
Charge profile discovery and table setup separately
before considering adaptive selection.

Replay [TMenu](Data/TMenu.csv) with `lake exe TMenuStudy | cmp - Research/Data/TMenu.csv`.

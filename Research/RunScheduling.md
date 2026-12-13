# When to switch to whole bytes

The [packed reader](PackedCounts.md) can remove a byte of four
continuation groups without touching the bit reservoir. It used
to try that trick before every group. This study characterizes
the whole set of legal schedules, including the behavior on an
incomplete final pair. It also gives an online setup decision
under an explicit information model.

## Geometry of one run

Use the `Zstd.FSE.Fields` namespace. Let P be the count of
leading one bits and r the number of bits already buffered.
The proof potential is

    M = floor(max(0,P − r) / 8).

`unavailable` proves a full-byte transition exists exactly when
M is positive. A full step reduces M by one. A scalar
continuation cannot increase it. In particular, after the first
failed full-byte test every subsequent such test in the same
run would fail (`permanently`). The executable checks the
buffer once. If eligible, it consumes the maximal run of FF
bytes, adds twelve per byte to the zero count and finishes
using ordinary two-bit reads. It never computes P.

`skipOnce_eq` proves the same value and exact residual state,
including all incomplete cases. The compiler simplification
`oneSweep` applies this identity to subsequent compiled readers.
The original semantics remain available for proof and the
counter experiment implements the original loop separately.

Let V be the number of scalar attempts, counting termination
or a final incomplete read. A schedule can take an available
byte or one scalar pair. `feasible` proves the exact set of
read counts (p,b) is given by

    0 ≤ b ≤ M,   p + 4b = V.

The upper bound follows from the potential. Every b is
attainable by taking that many initial bytes and finishing
with pairs. Thus the one-sweep reader uses the fewest
iterations, V − 3M. The proof makes no claim about strategies
outside these operations, such as a vector search or a
lookup covering a longer prefix.

## Constant prices and setup

Charge P₂ per scalar attempt, P₈ per full byte and A once if
any bytes are taken. An offline minimum occurs at b = 0 or
b = M. The price on positive b is affine. `corners` and
`minimumProof` establish both the bound and attainability.
The setup in this model is incurred only on use. Extra probes
are a separate measured dimension below.

If P₈ ≥ 4P₂ choose scalar. At zero setup and a cheaper byte
take the full prefix. Otherwise let D = 4P₂ − P₈ > 0.
A policy deferring setup for t eligible groups reads ordinary
pairs for up to 4t attempts and then executes the sweep if
still running. It never needs to know M in advance.
`delay_eq`, `quota` and `formula` prove the resulting outcome
and read counts. The number of bytes taken is max(0,M − t).

All schedules pay a common charge C = (V − 4M)P₂ + MP₈.
Subtracting it leaves an offline minimum of min(DM,A).
The threshold pays DM until M exceeds t, then Dt + A.
This is a discrete instance of the rent-or-buy problem.
No priority between storage, latency and CPU work is presumed.

### A tight deterministic rule

The information model reveals only that the next eligible group
exists. A policy can use the group index and its previous
decisions. It cannot inspect the remaining run before deciding.
Prices are fixed before the first group. Paying setup allows all
subsequent groups to be processed at the cheaper price.

Under this model the worst ratio **on excess cost** is

    R(t) = (Dt + A) / min(A, D(t + 1)).

The run M = t + 1 attains the ratio. For shorter runs any
overpayment is bounded by the same ratio. After purchase the
numerator stays fixed and the denominator cannot decrease.
`Online.guarantee` and `attained` prove the claims by natural
arithmetic. The zero-length case has zero excess and is handled
without division.

The ratio decreases on the left of the crossover and increases
on its right. Evaluate only max(0,⌊A/D⌋ − 1) and ⌊A/D⌋,
using cross products for comparison. `Online.minimax` proves
optimality among thresholds and `strict` proves R < 2.
`atMostTwice` retains the common charge in the stronger
inequality cost + C ≤ 2 × offline.

This also minimizes the worst excess ratio among all
deterministic policies with the given information. Follow a
policy on a continuing run. If it first selects a byte at
group t + 1, stop immediately after that group. If it takes
no byte in the first 2A groups, the ratio is already at least
two since D is a positive integer. `Online.adversary` and
`critical` formalize this argument. `horizon`, `witness_ok`
and `tight` realize every M using M bytes of FF followed by a
zero terminator. These are zero-run inputs. A fixed-size block
imposes an additional finite horizon. The minimax result makes
no claim for a policy that knows that horizon or sees future
bytes.

As a check, prices A = 11, P₂ = 1, P₈ = 1 select t = 3
and the worst excess ratio 20/11. At M = 4 with a final
terminating pair the total cost is 25 against 16 offline.
On a short run the same rule can avoid paying setup.
`adaptive` is an executable alternative. The integrated
reader uses the single sweep without assuming native prices.

## Oracles and frontiers

```bash
set -euo pipefail
lake build CountStudy SweepStudy
lake exe SweepStudy --oracle
lake exe SweepStudy --report | cmp - Research/Data/SweepPrices.csv
```

The oracle enumerates legal moves from the raw bit prefix and
phase, independently of `burst`. It checks 384 runs, 3,600
paths and 23,040 price cases. It also enumerates 65,520 policy
prefixes with setup from 1 through 6 and savings from 1
through 12, stopping after at most twice the setup. The
[price data](Data/SweepPrices.csv) compare scalar, sweep and
delayed costs per run and price tuple. The per-row flags mark
cost minima including ties.

[Corpus data](Data/SweepRuns.csv) compare scalar, repeated
checking and single sweep. Per source, level and column the
frontier minimizes loop entries, reservoir condition tests
and byte probes. Over all 907 transmitted tables and 1,597
zero runs, the scalar count was 1,855. Both batched versions
used 1,831 entries including eight whole bytes. Testing once
reduced residual condition checks from 1,831 to 1,597 and
byte comparisons from 392 to 321. All 165 rows retained scalar,
19 retained sweep and 16 retained the earlier method, including
ties. The shortcut is useful on long runs. Its gain on these
files is small. The earlier frequency data reproduced exactly,
and the 55 full-file comparisons plus both dictionary checks
passed again. No native throughput follows from these counts.

From the [corpus directory](Corpus.md), run

```bash
set -euo pipefail
export LC_ALL=C
{
  first=yes
  for f in *.bin
  do
    ../../.lake/build/bin/CountStudy --sweep "$f" > ../sweep-part.csv
    if [ "$first" = yes ]; then head -1 ../sweep-part.csv; first=no; fi
    tail -n+2 ../sweep-part.csv
  done
} | cmp - ../../Research/Data/SweepRuns.csv
```

For a port, test all residual bits once. When any buffered bit
is zero, finish this run with scalar reads. Otherwise remove
only leading FF bytes, preserving the residual bits, and finish
the remaining pairs normally. A price-based policy can delay
this test by four times the selected threshold. Keep the
terminating pair, checked arithmetic and input bounds. Cost
estimates must also account for setup discovery, branch
prediction, packing and the representation of partial reads.

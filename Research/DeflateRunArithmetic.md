# Exact width-run prices with at most seven candidates

## Scope

Fix a single run value w below 16, a length n and an
initial predecessor state, fresh or already w. Each
available command has a positive integer symbol price,
plus its prescribed extra bits. A zero price disables
a symbol. Require the code 18 price before extras to
be at most seven. Every transmitted alphabet meets
this assumption, as do many internal search tariffs.
No bound on n enters the proof.

## Decision

[NumberSearch](../RCompress/Algorithms/NumberSearch.lean)
implements this order.

1. On a positive width, a disabled 18 or fewer than
   eleven requested positions use the [fixed-count
   solver](DeflateFixedLong.md) at t = 0.
2. Otherwise offer the all-long solution. If any
   [early-exit condition](DeflateLongBracket.md)
   holds, accept it.
3. Add the at most six proposals at t = floor(n/138).
   Pick the least charge with a stable tie order. The
   pure solution comes first. No proposal means failure.

[SevenOptions](../RCompress/Cost/SevenOptions.lean)
proves the list contains at most seven feasible counts
for zeros and one for a positive value. At n = 148 with
complete fields [3,5,7,6,1,2,4,7], all seven are distinct
and feasible. This is sharp for this candidate generator.
It does not establish seven as a lower bound on
comparison operations for arbitrary algorithms.

[ArithmeticQuote](../RCompress/Algorithms/ArithmeticQuote.lean)
proves the same failure or minimum price as the [DP
solver](HeaderRuns.md). Equality covers every enabled
symbol combination and every possible arrangement of
run commands. The selected counts reproduce a legal
command list of the exact price. Ties can change the
order of commands and hence their bit patterns.
[QuoteArithmetic](../RCompress/Cost/QuoteArithmetic.lean)
bounds output work separately. For n positions emit
at least ceil(n/138) and at most n commands.

## Exact comparisons

`lake exe DZSolveStudy` uses an independent minimum-price
recurrence over consumed widths. It enumerates all length
choices in each enabled repeat interval. Each suffix has
a matching predecessor. A fresh first command cannot
be 16. Neither the count formulation nor the price
cutoffs are used to form the oracle. The [full table](Data/DZSolve.csv)
ranges over the four zero-run prices 0 through 7 and the
two positive-run prices 0 through 7, fresh and seeded,
lengths 0 through 318. The actual positive value is
eight. Only its direct rate and code 16 matter.

All 2,654,080 problems agreed, including 8,272 failures.
The solver retained 6,044,476 proposals and took the
immediate all-long path 1,723,296 times. There were
267,490 seven-proposal problems. The [routine subset](Data/DZSolveQuick.csv)
uses `--quick`. Both runs also compare command prices
against the original DP and read back 34 actual code
sequences with arbitrary trailing bits fixed to a
seven-bit test pattern.

## Port boundary

The price-only path needs no table indexed by remaining
run length. Evaluate a bounded set of natural-number
products, additions, divisions, remainders and price
tests. An online minimum can use one current best tuple.
The Lean code uses bounded lists for transparency. When
the winner must be transmitted, expand counts with the
[remaining-interval algorithm](DeflateRunCounts.md).
This separates candidate pricing from tracing commands.

The earlier row DP can generate up to 141 candidate
commands per zero position. Counts and commands are
different units. A model that charges integer division
or candidate filtering heavily can favor a different
method on short inputs. Selection work and emission
are separate, and actual CPU throughput is unknown.

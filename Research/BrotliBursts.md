# Sharing an equal-distance run across every entering history

After a long sequence of copies at the same distance the
[region test](BrotliRegions.md) may still leave all the decisions
pending. Can the cost of that sequence be computed only once, even
when eight different recent tuples enter the run?

This layer preserves the [exact frozen-header objective](BrotliSchedule.md)
for every cutoff and every feasible list of local-copy phrases.
No extra alphabet coverage is assumed. A repeated request means a
real copy whose distance is the current most recent distance. A copy
at a new distance changes the head and is processed separately.
Insertions and copy lengths within the run may all differ.

## Factorization

At a repeated request there are two kinds of action.

* Hold uses either an implicit command if allowed or the ordinary
  command with explicit code zero. It leaves the recent tuple
  unchanged. Let H be the lower available price including command
  extra bits.
* Push uses an ordinary command and any legal nonzero distance
  index. Its cost is E, the ordinary command and length extras,
  plus P(i), the cheapest available nonzero index including distance
  extras for entering slot i. It shifts the slot to floor(i/2).

P depends on the distance, configuration, prices and entering
history, independently of position in the run. The head stays
fixed. At the third push the slot must be zero and P(0) applies
to every further push. An unavailable price acts as infinity.
A zero-bit symbol can still be available.

Represent a script by the clipped push count t in {0,1,2,3},
where 3 includes larger counts. Charge H for each hold, E for each
push and P(0) for pushes beyond the third. This leaves at most three
unpaid tickets. The entering slot will determine those charges.

| t | Ending slot from i | Remaining payment |
| --- | --- | --- |
| 0 | i | 0 |
| 1 | floor(i/2) | P(i) |
| 2 | floor(i/4) | P(i) + P(floor(i/2)) |
| 3 | 0 | P(i) + P(floor(i/2)) + P(floor(i/4)) |

[BurstToll](../RCompress/Spec/BurstToll.lean) proves the payment
identity even if either side is unavailable. Prepending a push
shifts the prices of the remaining pushes. At saturation, exactly
one unpaid ticket becomes a P(0) ticket. This is an equality of
partial sums, so it never needs infinity minus infinity.
[BurstTicket](../RCompress/Algorithms/BurstTicket.lean) builds the
eight-entry table and proves availability and optimality using the
actual distance menu. [BurstActions](../RCompress/Spec/BurstActions.lean)
and [BurstLocal](../RCompress/Spec/BurstLocal.lean) relate the actions
to packet spelling and price. [BurstRoutes](../RCompress/Spec/BurstRoutes.lean)
establishes both refinements for complete scripts. Every returned
script with paid tickets renders a legal packet sequence, and every
priced packet sequence yields a script at most as expensive with
the same final history.

## Four values for the entire run

Process the run backwards, starting with (0,∞,∞,∞). If A through D
are the previous four costs then the next four are

    A' = H + A
    B' = min(H + B, E + A)
    C' = min(H + C, E + B)
    D' = min(H + D, E + C, E + P(0) + D).

[BurstMatrix](../RCompress/Algorithms/BurstMatrix.lean) stores one
witness per entry. [BurstMin](../RCompress/Algorithms/BurstMin.lean)
proves minimality and detects absent entries. Given a suffix row,
try all four endings from each enabled slot. Add the remaining
payment and suffix cost, then render the selected script using the
precomputed tickets. [BurstExit](../RCompress/Algorithms/BurstExit.lean)
proves reachability of each exit used. [BurstOptimal](../RCompress/Algorithms/BurstOptimal.lean)
proves this transformation preserves optimality with any correct
suffix, including an infeasible suffix.

[BurstScan](../RCompress/Algorithms/BurstScan.lean) determines
the live set after the run using at most its first three list cells.
The counter for equal requests saturates at three. This alone does
not flush the history. [BurstHybrid](../RCompress/Algorithms/BurstHybrid.lean)
proves the hybrid solver for any threshold. [BurstLoop](../RCompress/Algorithms/BurstLoop.lean)
compiles it into a tail-recursive scan recording reversed runs
and their crossing phrases followed by a backward fold. Avoid
reversing the items before the matrix calculation. The trace takes
linear space. Cost alone needs four current and four replacement
entries and eight tickets, besides the input, suffix row and
current offers. Witness lists still require linear space. Packet
restoration visits at most eight scripts of run length n and uses
the verified reverse accumulator. This method does not remove the
[late-decision obstruction](BrotliRegions.md).

## A sharp threshold under an explicit cost model

Count one candidate query per ordinary packet inspected by the
scalar solver, per template in the factored menu or per distance
candidate inspected while building the eight tickets. Charge
the table even for disabled slots and include rejected zero
indices. Query counts do not describe processor instructions.
The comparison separates the additional transitions and potential
packet restoration work.

Let B, C and D indicate equality of the run distance with the
base tuple's second, third and fourth entries. Let N indicate
a usable short selector based on the second entry, ignoring its
price. [BurstTags](../RCompress/Cost/BurstTags.lean) proves that
the ticket setup visits exactly 23 + 7B + 5C + D + 4N candidates.
Each copy adds two template queries, plus one for an eligible
implicit command.

Slot 7 is always live. After one, two and three repeats, slots 3,
1 and 0 are also live respectively. Each stays live thereafter.
The first five steps therefore pay at least 5, 4, 3 and 2 visits
to the alias menus of 7, 3, 1 and 0. Subtract the template costs
and table setup. The implicit command, when available, has at least
one counterpart on the ordinary side. The lower bound on the
difference after five copies is 11 + 4C + 4D + N. Each extra copy
contributes at least 12. [BurstFloor](../RCompress/Cost/BurstFloor.lean)
proves the following for all modes, histories, shapes and item lists.

    n ≥ 5  implies  ordinary ≥ factored + 11 + 12(n − 5).

An initial four A literals followed by length-70 copies from distance
four attains equality for every n ≥ 5 at default parameters. Four
copies take 30 ordinary queries versus 31 factored, so the universal
cutoff cannot be lowered for this implementation.
[BurstWitness](../RCompress/Experiments/BurstWitness.lean) proves
the source semantics and the entire equality family. The usual
one-block cap still applies when serializing.

## Evidence, limits and handoff

[DistanceStudy](../DistanceStudy.lean) checked the always-on solver
on the prior 2,940 exhaustive problems. A second oracle enumerates
the 704 command tags and resolves explicit indices by forward
distance arithmetic. It groups prefixes by actual recent tuple,
summing multiplicities and retaining the least price. All
continuations depend only on this tuple and the fixed request
stream. It compared the original solver and the new thresholds
one and five in 3,960 run problems across five histories, four
configurations, six tariffs, eleven run lengths through 33, three
insertion patterns and a three-phrase continuation. It counted
618,882,663,452,606,385,084,353,992,367 complete paths by
multiplicity with 462 infeasible problems. All minima agreed.
Packet ties also agreed in this sample, with no general tie theorem.

[Experimental rows](Data/Bursts.csv) use the same 66 fixed
Canterbury parses and swept recent initialization as the
[regional scheduler](BrotliRegions.md). Full solves at limits
one and five had the same prices and selected packets as the
original solver. Remaining policies are cost projections using the
proved substitution. Limit zero in the CSV labels the ordinary
control. In the executable engine a numeric threshold of zero
enables every nonempty run just like one.

| Limit | Queries | Additional edges | Restoration cap | Lower / higher query count vs ordinary |
| --- | ---: | ---: | ---: | ---: |
| Control | 8,948,604 | 0 | 0 | 0 / 0 |
| 1 | 4,562,932 | 3,148,532 | 580,368 | 8 / 58 |
| 3 | 3,990,634 | 2,653,628 | 516,274 | 18 / 6 |
| 4 | 4,005,214 | 2,524,912 | 492,997 | 21 / 0 |
| 5 | 4,055,828 | 2,423,816 | 475,869 | 21 / 0 |
| 16 | 4,983,741 | 1,716,834 | 350,285 | 12 / 0 |

Additional edges count the eight matrix transitions per factored
item plus four ending trials per live entering slot. The
restoration cap counts materialized packet positions for these
slots if every slot has a solution. The frontier minimizes the
three counts separately per file and parse with equal bytes.
811 of 924 rows are nondominated, including ties when thresholds
are indistinguishable. Common training and graph construction,
control flow, memory allocation, reversal, storage of witnesses
and target-dependent cost per candidate are outside these axes.

The data contain 50,890 runs with 348,222 repeated requests.
The longest run has 106 items. At limit five, 4,885,376 of the
4,892,776 saved queries come from kennedy.xls. There is no
corpus-wide reason to choose this execution path on every file.
Check prices separately from packet identity if changing the
order of proposals. Preserve the distinction between the two
zero-code forms and a push that happens to leave the tuple equal.
An unpriced symbol may make a category inaccessible. Discard it
before comparing remaining totals.

Brotli CLI 1.2.0 and Lean each recovered all 22 file streams.
The external CLI also recovered all twelve generated run
witnesses from length three to 4,096 at two configurations.
Prepare the [corpus](Corpus.md) and run from the root.

```bash
set -euo pipefail
export LC_ALL=C
lake build BurstStudy DistanceStudy Vectors
v=.lake/build/bin/Vectors
b=.lake/build/bin/BurstStudy
.lake/build/bin/DistanceStudy --oracle
.lake/build/bin/DistanceStudy --bursts
$b --vectors .lake/bursts
for f in .lake/bursts/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $b "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    for k in 1 5
    do
      $v br-bursts "$k" < "$f" > .lake/burst.br
      brotli -dc .lake/burst.br | cmp - "$f"
      $v unbr 1100000 < .lake/burst.br | cmp - "$f"
    done
  done
} | cmp - Research/Data/Bursts.csv
```

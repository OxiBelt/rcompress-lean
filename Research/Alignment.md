# Alignment at independent DEFLATE boundaries

The [direct splice](Splice.md) never expands the sum of
the raw byte lengths. It can move many compressed bits
when the next block starts within a byte. Here the goal
is to retain the option of reusing a whole byte string.
The [prior gzip join example](https://github.com/madler/zlib/blob/develop/examples/gzjoin.c)
illustrates empty blocks as aligners. The new question is
how to choose among *all* legal empty-block schedules
under a block budget and several objectives at once.

## Cheapest aligned pair

At position p an empty fixed block uses ten bits.
A stored block of length zero uses 35 plus padding(p+3),
so the result is byte aligned. An empty dynamic block
uses [at least 58 bits](DynamicMinimum.md), even under
the broader tree rule. Every silent block sequence
has no tokens by LZ progress. The
[minimum table](Data/AlignFees.csv) follows for any legal
filler alphabet admitting the three standard block forms.

| Incoming phase | Unconstrained action | Bits | Raw bytes above the sum of two separately padded lengths | Bits with one available block |
|---:|---|---:|---:|---:|
| 0 | Nothing | 0 | 0 | 0 |
| 1 | Stored | 39 | 4 | 39 |
| 2 | Three fixed | 30 | 3 | 38 |
| 3 | Stored | 37 | 4 | 37 |
| 4 | Two fixed | 20 | 2 | 36 |
| 5 | Stored | 35 | 4 | 35 |
| 6 | One fixed | 10 | 1 | 10 |
| 7 | Stored | 41 | 5 | 41 |

With zero blocks available only phase zero is feasible.
For positive budget, choose the fixed sequence if it
reaches alignment within the cap. Otherwise use stored.
[AlignMenu](../RCompress/Algorithms/AlignMenu.lean)
proves the unconditional optimum. [AlignSlide](../RCompress/Algorithms/AlignSlide.lean)
proves optimality for every cap, including the intermediate
two-block case. [AlignBytes](../RCompress/Cost/AlignBytes.lean)
gives the byte comparison. To compare against a direct
splice, add the one-byte saving of that splice when it
occurs. The worst difference is six bytes.

[Align.link](../RCompress/Formats/Deflate/AlignJoin.lean)
verifies both payloads and a cumulative output budget.
It emits the left side with a nonfinal flag, appends
the selected nonfinal empty blocks and preserves the
entire right side literally, including arbitrary final
padding bits. [AlignHead](../RCompress/Formats/Deflate/AlignHead.lean)
proves the carry implementation against open-ended
bit concatenation. With room for three fillers all
independently valid in-budget pairs are eligible.
Validation reads both inputs. The prototype still
regenerates the left prefix, materializes input bits
and keeps tokens. A caller may reuse a validated
right buffer with scatter/gather output if it stays
immutable for the required lifetime. Full wire length
and buffer lifetime must still be accounted for.

## All schedules reduce to three local choices

A workload is a nonempty ordered list of independent
raw payloads. The independent [plan relation](../RCompress/Spec/AlignPlan.lean)
allows an arbitrary sequence of valid silent blocks
before each component and even after the last one.
Payload bits are rewritten by the exact splice rule.
Charge final bit position, shifted work and total
inserted blocks. A component has an arbitrary nonnegative
weight and incurs it once at *any* nonzero entry phase,
and zero at phase zero. For example, count source bytes
intersecting the prefix up through its first alignment
boundary. Use different weights for different workloads.

For every such plan there is another no worse in **all
three coordinates**. This remains true after rounding
the end to bytes. Use just these options before each
component.

- Enter directly.
- At a nonzero even phase, use the shortest fixed sequence
  to align.
- At an odd phase, two or four, use a single stored block.
  At phase six the fixed choice wins at the same block count.

Omit trailing fillers. The reduction also covers optional
insertions before a first byte-aligned operand. It permits
less work or a lower position in one schedule to remain
incomparable with another schedule.

The key [invariant](../RCompress/Formats/Deflate/AlignReach.lean)
compares the new start p with reference start q. Keep
p ≤ q and b unused block credits. Require one of

    p + 10m ≤ q with (p + 10m) mod 8 = q mod 8 and m ≤ b
    p + 35 ≤ q and b ≥ 1.

These conditions compose, adding the credits. Any
[reference filler](../RCompress/Formats/Deflate/AlignCharge.lean)
preserves them when credited with its own block count.
A compressed block translates both positions equally.
A stored block keeps the end positions ordered and
resets both phases, discharging the first clause
with m = 0. If the reference enters a component at a
nonzero phase, enter directly and retain the credits.
If it enters aligned, spend at most the available credits
to enter aligned no later. Induction on the remaining
chunks proves the reduction. [AlignSound](../RCompress/Formats/Deflate/AlignSound.lean)
connects both schedules to decoding the concatenated
plaintext.

**Counterexample.** The fixed nonzero shift price
assumption matters. Start with one ten-bit empty fixed
block. The next block emits one low literal. Let
phases zero, four and all others have respective
shift prices zero, one and two. Inserting a single
empty fixed block reaches phase four. The triple of
total bytes, shift work and additional blocks is
(5,1,1). Direct gives (4,2,0), fixed alignment (8,0,3)
and stored alignment (9,0,1). None dominates the
one-block partial shift. [AlignTrap](../RCompress/Experiments/AlignTrap.lean)
checks these prices and proves raw-stream validity.
Retain more options if phase-specific costs matter.

## Checks and handoff

The independent oracle enumerates up to four insertions
from fixed, stored and the three complete minimum dynamic
examples, adding the sparse example under the canonical
rule. Across the eight phases, five budgets and both rules,
93440 candidate comparisons matched. The second test
uses 64 possible tail paddings, eight left phases and
four caps. All 1600 accepted combinations preserved
the right suffix and exact decoded bytes. The others
had insufficient alignment credit. Separate tests
reject a reference escaping into the previous stream,
excess output and trailing bytes.

The [eight mixed cases](Data/AlignTests.csv) and the
[eleven adjacent corpus pairs](Data/AlignCorpus.csv)
produce both one-block and unconstrained outputs.
GNU gzip 1.14 decoded all 38 wrapped outputs correctly.
For the corpus the direct payloads total 1466923 bytes.
Keeping the 733464 right-hand bytes intact raises this
total to 1466962. A cap of one raises it to 1466965.
These small byte changes do not imply any measured
throughput improvement. Consider source parsing, buffer
retention, output calls and the cost of additional blocks
in the future decoder. For individual pairs, use the
increment relative to direct, alongside the amount of
data whose relocation could be avoided.

After preparing the [level-six raw fields](Corpus.md),
run the following checks from the project root.

```bash
set -eo pipefail
lake build AlignStudy Pipe
lake exe AlignStudy --oracle | grep '80 budgets, 93440 candidate checks, 1600 unchanged suffixes'
lake exe AlignStudy --fees | cmp - Research/Data/AlignFees.csv
lake exe AlignStudy .lake/align | cmp - Research/Data/AlignTests.csv
for f in .lake/align/*.gz
do
  key=${f%.gz}
  .lake/build/bin/Pipe gzip 2 8 < "$f" | cmp - "${key%.1}.bin"
done
export LC_ALL=C
.lake/build/bin/AlignStudy .research-cache/align-fixtures | cmp - Research/Data/AlignTests.csv
.lake/build/bin/AlignStudy .research-cache/align-corpus .research-cache/corpus/*.bin | cmp - Research/Data/AlignCorpus.csv
for f in .research-cache/align-{fixtures,corpus}/*.gz
do
  key=${f%.gz}
  gzip -dc < "$f" | cmp - "${key%.1}.bin"
done
```

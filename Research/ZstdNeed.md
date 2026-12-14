# Inverting Zstandard sequence admission

## Question

Suppose we have the entropy-decoded sequence list and the sizes of
the output prefix and literal pool. What are *all* the window, seed
and output budgets under which execution succeeds? Can we find them
without regenerating anything? The [rolling replay study](ZstdSources.md)
characterizes all possible continuations under a fixed window.
Here the continuation is known and the window is a variable.

Use the [sequence relation](../RCompress/Formats/Zstd/Sequences.lean)
with its two documented boundary readings.
[RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.4)
measures distance after literals. The text uses a strict direct
bound. [Section 5](https://www.rfc-editor.org/rfc/rfc8878#section-5)
allows dictionary access at equality. The inclusive profile
accepts direct equality and closes dictionary access at equality.
Keep the choice explicit. Repeat offsets follow
[§3.1.1.5 with corrections](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html#section-3.1.1.5).
A zero literal run can switch the referenced slot or decrement the
first repeat.

## Derivation

At a match let `p` be the frame position including this command's
literals, and `d` the actual distance after resolving repeats.
Invert the guards independently.

| Start of match source | Dictionary bytes | RFC-text minimum W | Inclusive minimum W |
| --- | ---: | ---: | ---: |
| `d ≤ p` | 0 | d+1 | d |
| `p < d` | d−p | p | p+1 |

For a match spanning dictionary, frame and self-overlap the admission
decision is made once. The maximum of the two window floors equals
`1 + min(p,d)`. Join rows by coordinatewise maximum with identity
`(0,0,0)`. The two final floors differ by at most one byte. The
empty list has both floors zero. These statements apply before window
descriptor rounding or adding block constraints.

[WindowNeed](../RCompress/Formats/Zstd/WindowNeed.lean) proves
the local inversions, the two-rule bound and the associative join.
[SequenceNeed](../RCompress/Formats/Zstd/SequenceNeed.lean) proves
`Footprint.exact`, a bidirectional theorem about the existing
byte-producing evaluator. A successful probe computes the least
three coordinates and exact output count. Admission requires all
applicable coordinates and this count to fit simultaneously.
For arbitrary history, pool and dictionary contents of those lengths
a legal output exists. A failed probe makes execution impossible at
any window or dictionary length. The captured state also determines
the final repeat triple.

[NeedTransfer](../RCompress/Formats/Zstd/NeedTransfer.lean)
proves that any admissible context agreeing on the computed seed
suffix preserves the complete output and final state. Every shorter
dictionary fails. [SeedLower](../RCompress/Cost/SeedLower.lean)
goes further. Equal successful outputs force the two deepest
referenced bytes to agree, even across different dictionaries,
lengths and policies. The proof compares the first byte of a match
attaining the maximum, splitting the two executions at equal output
positions. Interior dictionary positions can have gaps.

## Alternatives and cost

* A test of the maximum distance misses the strict direct equality
  boundary. With repeat triple (1,4,8), zero literals and label 1,
  the required pair is (5,4) after four bytes and (3,4) after three.
* Using that maximum plus one is conservative and can be arbitrarily
  expensive at the sequence level. One literal followed by label
  `k+5` needs `k+1` seed bytes and windows (1,2). The
  `unbounded_gap` family uses mathematical offsets. Wire labels
  and actual dictionaries are bounded.
* A single rule chosen as universally stricter is unsound. A pair
  joined componentwise answers either request. For both rules,
  the larger coordinate suffices.

[NeedSweep](../RCompress/Formats/Zstd/NeedSweep.lean) gives a
tail-recursive implementation with the same result, including every
failure. Carry position, remaining literals, emitted count, three
repeat slots and three maxima. At each command resolve once, check
size, pool and positivity, merge the local row and advance. Append
the unused pool to the final count. For `s` commands and `m`
literals the emitted count lies in `[m+3s,m+131074s]`. Both window
floors are at most initial position plus output. The kernel processes
at most `s` steps and stores nine running natural numbers, excluding
the input and temporary arithmetic. Price each scalar arithmetic,
comparison and register transfer at one unit for O(s+1) work and
constant working words. For a fixed-width port prove bounds on the
counters and repeated offsets or check arithmetic. A sharp one-byte
difference in W can cross a descriptor step. No CPU claim follows.

The summary starts with explicit repeat slots and counts. Clipping
an already validated seed while keeping its parsed entropy state
does not justify constructing a shorter formatted dictionary with
the same identifier. Frame headers, block size limits, checksum
verification, dictionary registration and HTTP admission are
outside this sequence result.

## Reproduction

Run `lake exe ZNeedStudy` and compare with the
[recorded rows](Data/ZNeed.csv). The harness includes all zero,
one and two command lists with literal lengths 0 and 1, labels 0
through 8 and match length 3. Four additional lists exercise size
and repeat cases. Initial history and pool lengths independently
range over 0 through 3. Four repeat triples include deliberately
invalid slots. Each of 22,208 probes is compared with the byte
evaluator at two output caps, two rules, ten windows and five
seed lengths. There were 645,663 acceptances in 4,441,600 queries.
Clipping succeeded without changing output in 513,248 cases with
excess seed. Replacing the deepest required dictionary byte changed
output in all 284,468 accepted trials with positive seed demand.

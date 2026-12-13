# Minimum prefix descriptions for fixed Brotli widths

[The width-run study](BrotliRuns.md) solves one homogeneous run for
a given auxiliary code. Here the encoder chooses that code jointly
with the spelling of every run and compares the result with simple
descriptions. The wire rules are in [RFC 7932 §§3.2–3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.2).

## Contract

Use `RCompress.Brotli.Run.describe limit widths`. The input is a
complete width array with entries in 0 through 15, scaled Kraft sum
32,768, and length at most the declared alphabet size. Missing trailing
entries are zero. A zero means an inactive symbol. A single **main**
symbol with a zero-bit word is a separate simple code and has no
representation as such a complete array. Both singleton and regular
**auxiliary** alphabets are included in this optimization.

[optimal_description](../RCompress/Formats/Brotli/OptimalBook.lean)
proves existence, parsing with arbitrary remaining bits, canonical
word equality and minimum bit length. Competitors are all strings
accepted by the independently defined [prefix grammar](../RCompress/Formats/Brotli/Prefix.lean)
with the same active symbols and active word lengths. They need
not carry any array or script certificate. The bound is 38 + 4n
bits for n explicit main widths after removing trailing zeros.
The incumbent uses four-bit auxiliary words for widths 0 through 15,
no repeat commands and 18 two-bit fields. This is an upper bound for
writing an optimal code. It does not bound every legal spelling.

Optimizing the main **data** widths together with these header bits
is a separate problem. Payload-only optimality cannot establish
combined optimality. All comparisons in this study hold the main
code fixed.

## Construction and proof

1. Split at every width change. A command has a nonempty homogeneous
   output, so no command can cross a boundary. [RunSplit](../RCompress/Spec/RunSplit.lean)
   also proves the postcondition on the anchor and repeat tag for
   arbitrary scripts. [RunSeries](../RCompress/Algorithms/RunSeries.lean)
   composes the local optima with no artificial reset. Equal widths
   separated by zeros can still share the remembered positive width.
2. Record each run with its input anchor **before** regrouping.
   [PiecePrice](../RCompress/Cost/PiecePrice.lean) connects count-only
   prices to command charges. Condition on the two depths of tags
   16 and 17, each absent or 1 through 5. For a direct symbol w,
   only its own depth and the applicable repeat depth now affect
   its group. [WidthFees](../RCompress/Cost/WidthFees.lean) proves
   equality with the sum in original script order and checks that
   the emitted tag depths agree with the conditioning pair.
3. Visit the 18 fields in reverse transmission order. Initialize a
   suffix with zero cost at mass zero and no other reachable state.
   For each exact budget j in 0 through 32, try every depth d in
   0 through 5. Debit zero slots for d = 0 and 2^(5−d) otherwise.
   Add the group price and the transmitted field size. If j = 0,
   all remaining suffix fields are implicit. Omit the bits and still
   pay the price of using depth zero. In particular, an implicit
   zero can make the requested group infeasible. Retain one cheapest
   suffix per j. [AuxCapacity](../RCompress/Algorithms/AuxCapacity.lean)
   proves both realizability and coverage of every feasible rival.
   [AuxTable](../RCompress/Algorithms/AuxTable.lean) caches six prices
   across the 33 budget cells.
4. Read the final mass-32 cell in three places, after dropping the
   first three, two or zero fields. Pay for skipped symbols at
   depth zero and include the two mode bits. The openings share
   their common suffix in [AuxGrid](../RCompress/Algorithms/AuxGrid.lean).
   Never require every assigned symbol to appear. Depths 3 and 4
   have the same field cost as depth zero. An unused positive depth
   can complete the Kraft sum and shorten the entire message.
5. A singleton auxiliary code uses zero-bit words and must transmit
   every field after the skip. For each possible symbol take the
   largest permitted skip not hiding it. Encode its single positive
   field as depth three at the minimum two-bit cost. [AuxSingle](../RCompress/Formats/Brotli/AuxSingle.lean)
   proves sufficiency and the lower bound for all 18 symbols.
   [AuxLayout](../RCompress/Spec/AuxLayout.lean) handles the field
   permutation, stopping rules and mass. [AuxSelect](../RCompress/Algorithms/AuxSelect.lean)
   and [AuxWriter](../RCompress/Formats/Brotli/AuxWriter.lean) connect the
   selected price to the length of actual emitted bits.
6. At most four active main symbols permit a simple code. Try the
   permutations of those symbols and the legal tree selections.
   Check that the resulting assignment equals the padded target.
   [TinyOrders](../RCompress/Spec/TinyOrders.lean) and
   [TinyWriter](../RCompress/Formats/Brotli/TinyWriter.lean) recover
   every simple description, including unsorted transmissions.
   [WidthPad](../RCompress/Spec/WidthPad.lean) proves canonical
   bit preservation under zero extension. [AuxUnique](../RCompress/Spec/AuxUnique.lean)
   proves uniqueness of the stopped main array. [AuxOptimal](../RCompress/Cost/AuxOptimal.lean)
   inverts the grammar to cover all complex spellings.

## Size and work

[AuxWork](../RCompress/Cost/AuxWork.lean) proves a count by matching
a memoized recurrence with a duplicate-free exhaustive list. The
counts for 18, 16 and 15 available positions are 24,996,320,379,
2,402,589,835 and 706,619,280 respectively. Each counts complete
regular assignments with implicit trailing zeros restored. The same
assignment can be transmitted with different skips.

The transition model charges one probe per width tried per exact
capacity, including failures. Independently solving three openings
costs 36 × (18+16+15) × 33 × 6 = 349,272 probes. Sharing suffixes
costs 36 × 18 × 33 × 6 = 128,304. This model excludes collecting
run prices, allocation, comparisons within each minimum, code
construction and bit emission. The proof bounds the outer complex
menu by 126 offers and the simple menu by 48. The number of runs
cannot exceed n. The per-run price search uses at most three
choices with at most five repeat digits for n ≤ 1,128.

For a compact implementation, cache the grouped run statistics and
six column prices. Keep two rolling rows of 33 costs and a predecessor
depth per cell, at most 18 × 33 depths per price pair. Zero budget
implies a dropped field, so a separate transmit flag is unnecessary.
Save the best header or rerun the winning pair for reconstruction.
The proof model uses optional costs, arrays of choices and shared
lists. It does not prove byte usage of a packed implementation.
Keep absent, singleton and regular prices distinct. A regular
code with one-bit words is different from a singleton.

## Independent experiments

[AuxStudy](../AuxStudy.lean) walks raw digit choices in forward
order before fitting a code. For each resulting histogram it solves
a forward occupancy problem with the option of early termination
only if no future required symbol remains. Auxiliary symbol order
and field charges are literal test constants. This oracle avoids
the run envelope, the two conditioned prices and the reverse table.
Simple costs use sorted positive main lengths. The study checks
each emitted word against the canonical numeral and consumes it
through the decoder.

The 1,245 complete stopped arrays of length two through six have
1,287 command scripts. A complete binary tree with at most six
leaves has depth at most five because each level on a longest
path needs a distinct sibling subtree. The denominator 32 therefore
suffices here. Testing exact-length and 256-symbol declarations
gives 2,490 minima. Among cases admitting both formats, simple won
279, complex won 258 and three tied. Two one-bit symbols at the
start of a byte alphabet need just 12 bits in complex syntax against
20 in simple syntax. With alphabet size two the simple code wins at
six bits. Always favoring simple codes on small support is unsound.

[Fixtures](Data/AuxFixtures.csv) include leading gaps to 1,128
symbols, depth 15, complete flat codes and zero gaps across a repeat
boundary. Every emitted complex winner is also compared against
independent refitting of its own histogram. On gaps of 1–4 and
9–14 zeros, all scripts are additionally enumerated. The test
driver checks suffix preservation and all truncations on selected
headers. A 256-way flat code again costs 28 bits. Its four unused
fillers can occupy a different set of fields from the explicit
[minimum witness](../RCompress/Experiments/FlatWitness.lean).

## Workload results

The [corpus data](Data/Auxiliary.csv) use the
[Canterbury protocol](Corpus.md) and independent Lean
[length-limited training](../RCompress/Prefix/Histogram.lean).
Train 256 byte widths with maximum depth 15 on each entire source
and separately on each consecutive 16,384-byte chunk. The tests
deliberately isolate complex description cost from the payload.
These are experiments on literal histograms, without a preceding
LZ parse. Three single-value chunks of ptt5 at offsets 32,768,
491,520 and 507,904 have a combined size of 38,080 bytes. The
driver verifies that condition and reports them on stderr.
Single-leaf data codes belong to the simple grammar.

For the direct baseline use the explicit main widths themselves
as commands. For greedy take the maximum possible repeat suffix of
each run. Optimize the auxiliary description **exactly** for each
fixed histogram using the independent oracle. The fourth column of
costs below sums the lower of these two costs on each input. Joint
permits any mixture. All costs are bits.

| Population | Bytes | Direct | Greedy | Per-input minimum | Joint | Strict joint wins |
|---|---:|---:|---:|---:|---:|---:|
| 11 whole files | 2,810,784 | 5,765 | 4,981 | 4,968 | 4,954 | 5 |
| 175 chunks | 2,772,704 | 79,261 | 64,125 | 64,106 | 63,764 | 102 |

No selected joint winner needed unused auxiliary symbols on these
186 inputs. Greedy was worse than direct on one whole file and
two chunks. On sum.bin it spent 877 bits against 864. Treat the
342-bit gain over per-chunk selection as a small reduction in
header cost. There is no evidence here that always paying the
search cost improves throughput or even final byte count.
Keep one frontier per input and cost model. Payload bits, bytes
after padding, encoding work and decode work can order choices
differently.

## Replay

```bash
set -euo pipefail
lake build AuxStudy
exe=.lake/build/bin/AuxStudy
$exe --oracle
$exe --synthetic | cmp - Research/Data/AuxFixtures.csv
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/aux-part.csv
    if [ "$first" = yes ]; then head -1 .lake/aux-part.csv; first=no; fi
    tail -n+2 .lake/aux-part.csv
  done
} | cmp - Research/Data/Auxiliary.csv
```

Use bytewise filename ordering. The table gives the main active
symbol count, stopped length, run count, three costs, winning skip,
field count, unused positive entries, command count and command
bits. It preserves ties and losses. For an independent port,
recheck singleton auxiliary symbols, the two distinct simple
four-symbol shapes, leading gaps, the zero price versus missing
price distinction, the first repeat using eight and the reset at
a literal before measuring a different work model.

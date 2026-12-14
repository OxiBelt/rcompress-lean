# Sharp small-parse cutoffs for DEFLATE

A parser has already chosen a list of literals and copies.
Before training, can an encoder rule out **every**
complete-profile dynamic block on those same tokens?
For these classes the answer is yes.

| Condition | Fixed costs no more through | First possible byte loss |
|---|---:|---:|
| Any starting history | 8 tokens | 9 tokens, using a preset |
| At least one literal, or empty initial history | 9 tokens | 10 tokens |
| Only literals | 10 tokens | 11 tokens |

The guarantees compare unpadded bit lengths. All three
counterexamples lose a whole byte starting at bit zero.
The results depend on the [complete-tree profile](DynamicMinimum.md),
the [fixed bands](Fixed.md) and maintaining the same
tokens and block boundaries. They leave room for a different
parse or a different split. A tie goes to fixed over dynamic.

## What makes the cutoffs sharp

Compare the bit strings after their equal three opening
bits. Fixed has a seven-bit terminator. Dynamic has header
H and an end code of e bits, with H+e ≥ 87.
This leaves a deficit of at least 80 bits. All length
and distance extra bits cancel. Only the leaf prices
remain to pay back this deficit.

A literal saves at most seven bits for byte values 0…143
or eight for 144…255. For copies, replacing a five-bit
distance by a one-bit code saves at most four. Replacing
a seven-bit length code saves at most six. A length
symbol at or above 280 has eight fixed bits, so it might
appear that eight such copies could save 88 bits.

[IslandWork](../RCompress/Cost/IslandWork.lean)
and [IslandSpace](../RCompress/Cost/IslandSpace.lean)
close this gap. Locate the run containing the end marker
at slot 256. It is positive and can cover at most six
positions. A prefix of at least 251 widths precedes
that run. For B command bits covering N widths,

    2N ≤ 5B + 236 floor(B/8).

When counting through a required positive slot the last
long zero command must leave at least one more bit.
The corresponding term becomes 236 floor((B−1)/8).
The first inequality forces at least 16 bits before
the run containing the terminator. The run and suffix
need at least ten bits to reach another positive slot
at 280 or later. If a one-bit data code is present,
the metadata must include at least 18 entries, costing
at least 68 bits. Thus H ≥ 94, making the deficit
at least 88. Otherwise a high length code saves at
most six bits too.

[DebitBound](../RCompress/Cost/DebitBound.lean)
establishes a more general result. Let L add the
literal savings above and ten per copy. Let U add
one more for each high length symbol. With F and D
denoting fixed and dynamic bit lengths,

    F + 80 ≤ D + max(L,U−8).

All subtractions in the executable guard are truncated
natural subtractions. The right-hand allowance is at most
80 for up to eight tokens or up to ten literals.

## One literal changes the calculation

Let a be any literal in the block. Consider an active
copy symbol pair. A saving above nine requires at least
one one-bit leaf in the pair. For high lengths a saving
of ten then faces the 88-bit deficit. A saving of
eleven for high lengths, or ten for lower lengths,
requires **both** leaves to have width one.
In this case Kraft capacity forces the distinct literal
and terminator leaves to have width at least two.

The combined width vector now contains at least two ones
and two other positive values counting multiplicity.
[MixTally](../RCompress/Cost/MixTally.lean) partitions
commands by direct one, other direct, 16, 17 and 18.
[MixActive](../RCompress/Cost/MixActive.lean) recovers the
mandatory direct declarations even in repeated runs.
At least three distinct command symbols are necessary in
any competing short header. Only one of those can cost
one bit. [MixCost](../RCompress/Cost/MixCost.lean)
relaxes prices to one for a selected category and two
for every other category, keeping extra bits.

With fewer than 32 command bits there must be at least
two long zero commands before the positive position
256. Each costs at least eight bits. The direct and
repeat constraints force at least eight more bits. If
the vector has at least 282 entries, the 26 remaining
positions from 256 onward need enough non-long commands
for a further eight bits, or another long command.
[MixLower](../RCompress/Cost/MixLower.lean) proves the
two bounds. [MixPair](../RCompress/Cost/MixPair.lean)
lifts them into H ≥ 92 generally and H ≥ 100 for
the high symbol. With e ≥ 2 the deficits are now at
least 87 and 95. The literal saves at most seven.

[MixTicket](../RCompress/Cost/MixTicket.lean) uses this
accounting to prove that replacing one literal and
eight instances of any one active token cannot pay
more than the deficit. Subtract the literal's saving
and divide the remaining allowance by eight. Every
token individually fits this integer price. Therefore
any eight may be mixed. [Nine](../RCompress/Cost/Nine.lean)
and [AnyLiteral](../RCompress/Cost/AnyLiteral.lean)
give the nine-token theorem. Reordering occurrences for
price analysis leaves the actual LZ execution order intact.
A nonempty valid parse from an empty history has a
literal first.

## The decision rule

At bit position p let r = (p+F+7) mod 8. This is the
number of bits by which the fixed representation could
shrink while retaining the same rounded end byte.
[ProbeTwelve](../RCompress/Algorithms/ProbeTwelve.lean)
proves the resulting byte test. It is suitable for a
terminal block. At an interior boundary, retain bit phase
unless all later prices are known insensitive to it. Use
the unrounded guarantees for bit-count comparisons.

The executable [simplification](../RCompress/Algorithms/CheapTest.lean)
uses just L. In order to change a passing comparison
by adding U−8, the parse would have to contain at least
nine high copies. Those alone cost 90 in L, already
above the largest byte threshold. For exactly nine
tokens L ≤ 88 holds precisely when a literal is present.
The resulting guard is

    (count ≤ 9 and L ≤ 88) or L ≤ 80+r.

A token adds at least seven to L. More than twelve
tokens can never pass. The last test can matter even
with known count. Eleven zero literals followed by a
copy of length three at distance nine pass at p = 0.
Twelve zero literals fail. Both are valid and have
identical first eleven tokens. This establishes the
sharp lookahead for this rule, independent of whether
other sound selection rules would accept more parses.

[CheapScan](../RCompress/Algorithms/CheapScan.lean)
implements the test with a counter, a running total and
a phase. Initialize at (p+1) mod 8 for the control bits,
terminator and rounding. Use arithmetic length and
distance bands, updating phase by the fixed token price.
The scanner inspects up to twelve tokens and one further
list cell. [CheapRoom](../RCompress/Cost/CheapRoom.lean)
injects these summaries into 1976 slots, or eleven
logical bits. The Lean fields are naturals. Space for
parser or encoder buffers is additional.

Use `Screen.writer` on the parser output and original
message. On success it skips training, both dynamic trees,
the width optimizer and the entire dynamic writer. Compare
fixed against stored with the original stored-first tie.
Otherwise use the complete reference selector.
`Screen.selected` proves exact byte equality for any
legal parse and history. If the parser already exposes
a count, reject the shortcut immediately above twelve.
Branch, counter and table costs can outweigh savings on
long inputs. A false result gives no proof that dynamic
wins.

## Tests and limitations

[SharpDebit](../RCompress/Experiments/SharpDebit.lean)
certifies both stream relations and strict byte losses
for the following [boundary examples](Data/DebitCuts.csv).
Each copy has distance one and length three.

| Starting history and parse | Fixed bits | Dynamic bits | Fixed bytes | Dynamic bytes |
|---|---:|---:|---:|---:|
| Preset FF, nine copies | 118 | 109 | 15 | 14 |
| Empty, FF then nine copies | 127 | 117 | 16 | 15 |
| Empty, eleven FF literals | 109 | 102 | 14 | 13 |

The independent gzip and zlib decoders accepted all
six wrapped examples. They use explicitly chosen trees.
A particular trained writer can miss these prices.

The [phase oracle](Data/DebitChecks.txt) uses token
counts 0…13, each population of low literals, high
literals and copies, all eight incoming phases and,
when copies occur, all eight possible aggregate residues
of extra bits. It compares against actual fixed body
lengths, using a representative order. Of 29960 cases
13206 passed. A second comparison runs the three
witness families at 14 different repetition counts.
Across all phases the guard preserved all 103 dynamic
wins out of 336 comparisons. The only unpruned tie
was eleven high literals at incoming phase three.
All 42 whole outputs matched the original trained
selector and decoded correctly.

The [per-workload table](Data/DebitCorpus.csv) samples
32 starts spread evenly from the beginning to the
last full slice at each of ten lengths in each
[Canterbury file](Corpus.md). Parse each slice
independently by greedy indexed search with 128 buckets
and depth eight. The result is a count of training
attempts that the test would bypass.

| Input bytes | Slices | Skipped |
|---:|---:|---:|
| 8 | 352 | 352 |
| 9 | 352 | 352 |
| 10 | 352 | 352 |
| 11 | 352 | 350 |
| 12 | 352 | 60 |
| 13 | 352 | 67 |
| 16 | 352 | 41 |
| 24 | 352 | 36 |
| 32 | 352 | 32 |
| 64 | 352 | 25 |

Among 3520 slices, 690 passed at eight tokens or fewer,
335 at nine, 633 more by bit allowance and nine further
cases by rounding. Short slices are deliberately
overrepresented. Do not extrapolate the aggregate
1667 skips to normal block sizes or CPU throughput.
The extra phase calculation had few unique hits in
this experiment.

```bash
set -eo pipefail
export LC_ALL=C
lake build DebitStudy Pipe
lake exe DebitStudy --oracle | cmp - Research/Data/DebitChecks.txt
lake exe DebitStudy --vectors .lake/debit | cmp - Research/Data/DebitCuts.csv
for f in .lake/debit/*.gz
do
  .lake/build/bin/Pipe gzip 1 28 < "$f" | cmp - "${f%-*}.bin"
done
for f in .lake/debit/*.zz
do
  .lake/build/bin/Pipe zlib 1 27 "${f%.zz}.dict" < "$f" | cmp - "${f%-*}.bin"
done
.lake/build/bin/DebitStudy .research-cache/corpus/*.bin | cmp - Research/Data/DebitCorpus.csv
.lake/build/bin/DebitStudy --vectors .research-cache/debit | cmp - Research/Data/DebitCuts.csv
for f in .research-cache/debit/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
done
for f in .research-cache/debit/*.zz
do
  python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' "${f%.zz}.dict" < "$f" | cmp - "${f%-*}.bin"
done
```

The external dictionary check only invokes the Python
binding to the reference zlib decoder. Gzip files use
GNU gzip. All algorithm selection and oracle execution
take place in Lean.

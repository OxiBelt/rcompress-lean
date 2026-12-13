# Optimize sparse FSE weight tables on actual bytes

## Wire objective and reach

Zstandard can transmit literal weights using direct nibbles or a
two-state FSE stream. See [RFC 8878 §4.1.1](https://www.rfc-editor.org/rfc/rfc8878#section-4.1.1)
and [§4.2.1](https://www.rfc-editor.org/rfc/rfc8878#section-4.2.1).
This experiment extends the [dense minimax study](WeightBank.md)
to optional zero frequencies, both signs of unit mass and both
accuracy logs.

The exact version minimizes description **bytes** for a given
complete literal tree over all direct encodings and all compressed
encodings in the following class. Positive normalized counts must
be powers of two. Zero and the special minus-one count are allowed.
The approximate version is never more than one byte larger in the
same class. Both results include the tag. General non-dyadic
distributions and changing the outer tree are open comparisons.

[The wire relation](../RCompress/Spec/SparseRival.lean) uses the
independently defined count, state, header and nibble grammars.
It includes alternatives with other state initializations, padding
or split zero runs. [WeightOptimum](../RCompress/Cost/WeightOptimum.lean)
proves the exact and additive comparisons, the bound against the
old dense writer, and readback with an arbitrary following suffix.

## Derivation

Let `d` be five or six. A positive tag `k <= d` denotes count
`2^(d-k)`. Tag `d+1` denotes minus one. Both unit tags cost
`d` transition bits. Zero represents a hole. There are twelve
possible weight values. Store for each a required flag from **all**
explicit weights and a usage count from the list excluding its
last two entries. Charging all observations overprices terminal
symbols. Removing them from the required set can omit a necessary
decoder state.

For a positive power-of-two mass every interval assigned to the
symbol has the same width. The same is true for the negative unit
count. Both initial states need `d` bits and the alternating writer
can stop with zero unused bits. If the normalized count fields have
`H` bits and the charged transition bill is `T`, the payload is

```text
floor((4 + H + 7) / 8) + floor((2d + T) / 8) + 1
```

These two alignments are independent. The four bits select accuracy
and the one-byte increment accounts for the reverse marker even
when the useful data end on an exact byte boundary.

* [SparseSpec](../RCompress/Spec/SparseSpec.lean) defines admissible
  frequencies, demand coverage and the complete price.
  [SparseLayout](../RCompress/Formats/Zstd/FSE/SparseLayout.lean)
  connects them to the actual spread, proves multiple positive
  masses in the absolute-count sense, and supplies decoder cells.
* [SparsePrice](../RCompress/Cost/SparsePrice.lean) proves existence
  and equality to the serialized cost when the payload fits.
  [SparseConverse](../RCompress/Formats/Zstd/FSE/SparseConverse.lean)
  recovers an admissible solution from a received integer table
  and the symbols actually emitted by its two-state decoder.
* [SparseMinimum](../RCompress/Cost/SparseMinimum.lean) proves that
  grouping the complete consecutive run of zero counts cannot lose
  to splitting it. A maximal run of length `r > 0` costs the
  bounded field for the first zero plus `2 ceil(r/3)` bits.
  Unused bits at the end of the stream cannot improve the byte cost.

## Build from high symbols down

Work from the end of the alphabet toward symbol zero. A suffix
record holds its tags, total absolute mass `m`, phase of the
leading zero run, `H` and `T`. Start with the empty suffix.
An unneeded symbol may be assigned positive mass as well as skipped.
For each predecessor consider these operations.

* Adding a nonzero signed count `x` gives a new mass
  `n = m + abs(x)`. Price the bounded field for `x+1` at upper
  bound `n+1`, add the usage times the transition width and reset
  the zero phase. Reject mass above `2^d`.
* With no required observation, a zero placed ahead of an empty
  suffix is implicit and costs nothing. For a nonempty suffix the
  first zero costs its bounded field and two bits. Subsequent
  zero additions cost two more bits when the old run length is a
  positive multiple of three, zero otherwise. Thus four phases
  suffice. [ZeroPhase](../RCompress/Formats/Zstd/FSE/ZeroPhase.lean)
  proves the recurrence against actual count serialization.
* [SparseStep](../RCompress/Algorithms/SparseStep.lean) proves that
  these operations preserve admissibility and generate every
  admissible solution. At termination require exact mass.

For the exact search group suffixes by `(m, phase, H mod 8)`.
Keep one minimum of `H+T` per group. A common extension changes
both bills by identical increments. Equal header residues convert
a difference in count bits to a whole number of bytes. Thus a
smaller combined bill cannot increase the rounded cost. Dropping
the residue leaves at most a one-byte loss **over the whole search**,
since combined-bit dominance persists through every extension.
[Key proof](../RCompress/Algorithms/SparseKey.lean) and
[dynamic program](../RCompress/Algorithms/SparseDP.lean).

The exact row has at most `32*(2^d+1)` records. The approximate row
has at most `4*(2^d+1)`. Evaluating both accuracy logs for twelve
symbols needs at most 288,384 and 36,048 attempted extensions,
respectively. Those are bounds on transition attempts. Array initialization,
list allocation, field-length evaluation and table emission are separate.
The prototype materializes the current candidate list before compaction.
A later implementation can insert each transition into a new dense row
as it is generated. Retain backpointers or the short tag lists for replay.

[SparseWork](../RCompress/Cost/SparseWork.lean) also proves that a
combined deficit of seven bits cannot be repaid by any future alignments.
Six can. Eight equal-sum alternatives can each be the unique minimum
for some alignment pair in the abstract arithmetic model. That example
does not establish joint reachability in a specific weight stream.

[The dense fallback](../RCompress/Cost/SparseFallback.lean) is inside
this larger class. A complete tree always admits a compressed payload
within 107 bytes for the exact method or 108 for the approximate method
when at least two weights are explicit. [WeightChoice](../RCompress/Algorithms/WeightChoice.lean)
keeps the direct option wherever legal and handles a single weight.
[SparsePolicy](../RCompress/Algorithms/SparsePolicy.lean) connects this
choice to the forward writer and proves the same local section
comparisons with the original trained selector at the same incoming
state. The cross-block qualification in [TreeExchange](TreeExchange.md)
still applies. The earlier three-byte exchange header gate depends on
the dense serializer and is **not established** for the sparse one.

## Counterexamples and data

The cheap method saves transition bits on a deterministic tree whose
counts for byte `i+19` are `1+(23*i*(i+17) mod 65)` for
`i = 0..72`, plus one occurrence of byte 120. Both selected
tables use log five.

| Method | Count bits excluding log | Transition bits | Total including tag |
| --- | ---: | ---: | ---: |
| Dense | — | — | 45 |
| One label per mass and zero phase | 30 | 270 | 42 |
| Exact | 28 | 274 | 41 |

The 280 useful state and transition bits on the approximate path
require 36 bytes with the marker. The exact path's 284 need the same
36 bytes. Meanwhile the count header shrinks from five bytes to four.

The independent [oracle](../SparseStudy.lean) enumerates signed integer
tables on at most four indices and serializes the two-state streams.
It covers all words of lengths two through four on four symbols at both
logs, including words which do not represent real outer trees. All 672
search results matched the minimum across 11,880 valid wires. The
approximation missed on 43 instances.

The [84 independently trained block books](Data/Sparse.csv) come from
the three parsers and fixed cuts of [ForwardLiterals](ForwardLiterals.md).
Price every varied literal pool, even when the block might use storage.
Every exact description was smaller than its dense counterpart. In
aggregate the dense, approximate and exact descriptions cost 5,216,
4,785 and 4,778 bytes. There were seven one-byte misses. Eight exact
winners used log six and 64 used a negative count. The original dense
hard witness goes from 108 to 94 bytes.

[Frontiers](Data/SparseFrontier.csv) minimize bytes, DP extension attempts
and peak retained labels per book. The dense baseline has zero sparse
extensions, with separate package-merge and histogram costs. Across
all books the approximate and exact variants tried 574,857 and
3,863,126 transitions. The extra seven bytes saved in aggregate by
the exact path need to justify additional cost for a particular
workload. No throughput inference is warranted.

Zstandard CLI 1.5.7 recovered each [Canterbury input](Corpus.md)
in four modes, 44 frames total. The two greedy modes differ in
precision. Identity and DP use exact sparse prices.

```sh
lake build SparseStudy Vectors
tool=.lake/build/bin/SparseStudy
"$tool" --oracle
"$tool" --hunt
"$tool" .research-cache/corpus/*.bin | cmp - Research/Data/Sparse.csv
"$tool" --frontier Research/Data/Sparse.csv | cmp - Research/Data/SparseFrontier.csv
for file in .research-cache/corpus/*.bin
do
  for mode in sparse-only sparse sparse-near sparse-dp
  do
    .lake/build/bin/Vectors zstd-code "$mode" 131072 16 < "$file" |
      zstd -qdc | cmp - "$file"
  done
done
```

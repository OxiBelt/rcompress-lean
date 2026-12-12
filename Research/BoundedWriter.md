# Handoff · Bounded bit emission and drain scheduling

The [field model](Bits.md) gives exact packing semantics. The
[indexed parser](IndexedMatches.md) can now generate enough tokens
that recursive list construction and retaining every bit at once
are significant concerns. This layer feeds packed fields directly
into an append-only array and proves equality with the earlier writer.

## Word operations

A `Wire.Writer` contains the completed output and a low-first pending
integer with a bit count. A valid pending word has no nonzero bits
beyond its count. Appending a field of value x and size w at occupancy
s adds x × 2ˢ and raises occupancy by w. A drain repeatedly emits
the low octet, divides by 256 and decreases occupancy by eight.
`Reservoir.peel` proves one step. `Writer.drained` proves the
original bit sequence is unchanged, the new occupancy is the
old one modulo eight, and exactly the old count divided by eight
full bytes were appended.

For capacity W and fields of at most W−7 bits, drain immediately
before an insertion that would exceed W. `push_size`, `push_width`
and `fit_prefix` bound the accumulator after every prefix.
`feed_append` permits arbitrary token group boundaries.
`finish_eq` proves final equality with the bit-level packer including
zero fill. The implementation uses Lean naturals. A fixed-width
translation must separately handle a shift by the word width,
including a zero-width field at full occupancy. Never evaluate a
too-wide intermediate before taking the drain branch.

## Which groups to choose?

For indivisible fields in a fixed order, the oracle can either keep
the current word or emit its complete bytes first. `Grouping.Move`
requires enough capacity and rules out a useless empty drain.
`Schedule` enumerates legal choices independently of the planner.

Prove a prefix invariant against **every** schedule. The two
occupancies agree modulo eight. Either the greedy plan has spent
strictly fewer drains, or the counts tie and greedy occupancy is
no greater. When greedy catches up on count, the modulo-eight phase
makes its occupancy no greater than the competitor's. At termination
the invariant implies minimal drain count both before and after the
last complete-byte flush. The partial final byte is common to all
schedules. `invariant`, `best`, `terminal` and `optimal` prove the
argument. `Writer.plan_eq` and `minimum_drains` link it to the
instrumented writer.

A conservative policy reserves seven bits for every group, even
when the current phase needs fewer. `conservative_legal` shows that
policy is feasible, and `no_more` proves that using actual occupancy
cannot increase drains. Eight 8-bit fields in capacity 64 give a
strict one versus two example. Each drain still writes every
complete byte. Fewer calls do not imply fewer store instructions,
less output traffic or faster execution. A latency-sensitive writer
may intentionally issue an early drain.

## Arithmetic DEFLATE fields

The [independent DEFLATE tables](Fixed.md) determine a piecewise
inverse with one exception. For a field x, subtract δ to form u.
The zero-based symbol, width and extra value are

```text
w = max(0, floor(log₂ u) − shift)       with log₂ 0 defined as 0
index = 2^shift × w + floor(u / 2^w)
extra = u mod 2^w
```

Use (δ,shift) = (1,1) for distances and (3,2) for lengths.
Length 258 instead selects index 28, zero width, zero extra.
`Arithmetic.regular` proves the inverse from band shape,
and `distance_eq` and `length_eq` discharge the actual table
obligations over all legal values. Production code must account for
the zero argument of any bit-scan primitive.

`Packed` uses 288 fixed literal/length records and 30 distance
records. Store the reversed Huffman numerals and their lengths.
Append the arithmetic extra bits directly. `token_eq` and
`token_bits` prove exact output and a 31-bit maximum token width.
A capacity of 38 bits is sufficient including carry. The default is
64. `Packed.equal` proves bit-for-bit equality for every permitted
parse. `Packed.size` proves the byte counts used by the earlier
match survey. `Packed.tuned_exact` uses an exact size comparison
to avoid constructing an unused fixed or stored block. Gzip and
zlib use the same body, with correct trailers and optional preset
history. `gzip_roundtrip` and `zlib_roundtrip` cover every indexed
search depth and slot count.

## Evidence

`lake test` compares the planner with 1,164,555 schedules from
131,064 problems across widths 1, 4, 7 and 9, sequences of lengths
zero through six, all eight initial phases and capacities 16, 24
and 32. It beats conservative reservation in 35,394 problems. The
suite also checks all 32,768 distances, all 256 legal lengths, tail
handling and streamed writes at four capacities.

The [44 corpus measurements](Data/Writer.csv) use 65,536 buckets
and depth 16. On kennedy.xls, capacity 64 reduced modeled drains
from 55,962 to 51,550. On alice29.txt they went from 12,482 to
11,736. Both choices emit exactly the same bytes. Reproduce from
the repository root after [preparing the corpus](Corpus.md).

```bash
lake build
.lake/build/bin/WriterStudy .research-cache/corpus/*.bin > .research-cache/writer.csv
cmp .research-cache/writer.csv Research/Data/Writer.csv
```

For independent vector checks run from the corpus directory.
All 44 raw streams matched their expected sizes at the 65,536-slot
rows of [Matches.csv](Data/Matches.csv) and passed Lean's full
inflater. All 11 streams per wrapper passed Lean and the independent
command-line decoders.

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.bin; do
  for d in 1 4 16 64; do
    "$v" indexed-fixed "$d" < "$f" > "$f.index$d.raw"
    "$v" inflate 1100000 < "$f.index$d.raw" | cmp - "$f"
  done
  "$v" indexed-gzip 16 < "$f" > "$f.index.gz"
  gzip -dc < "$f.index.gz" | cmp - "$f"
  "$v" gunzip 1100000 < "$f.index.gz" | cmp - "$f"
  "$v" indexed-zlib 16 < "$f" > "$f.index.zlib"
  pigz -dc < "$f.index.zlib" | cmp - "$f"
  "$v" unzlib 1100000 < "$f.index.zlib" | cmp - "$f"
done
```

The pending word bound excludes the complete result, match index,
token list and symbol tables. The byte-array output path is a
refinement of the fixed writer. Extending table packing to arbitrary
dynamic trees requires a separate width bound and table cost.

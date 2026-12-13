# Formatted dictionaries and the shortest full-span Huffman tree

The [reader](ZstdDecoder.md) accepts raw content and formatted
Zstandard dictionaries. This study adds serialization against the
same independent [RFC 8878 §5 grammar](https://www.rfc-editor.org/rfc/rfc8878.html#section-5).
A dictionary contains out-of-band data. Include its size once
per actual transfer or provisioning event when comparing choices.

## Serialization and the repeat limit

In `Zstd.Dict`, `Content` holds an ID, three initial repeats
and content bytes. `Tables` is the decoded entropy state.
`Spelling` contains one description of each table. The
independent `Sends` predicate checks each description. The
formatted order is a four-byte magic, four-byte ID, literal
Huffman tree, offset table, match-length table, literal-length
table, three four-byte repeats, then content. Numerical fields
are little endian. The two length tables switch order relative
to the sequence header. Zero is unavailable as a formatted ID.

`pack` and `inverts` establish validity and readback.
`complete` proves every admitted formatted dictionary has
such a decomposition reproducing its exact bytes. This retains
noncanonical table spellings. For construction from numerical
parameters, `Parameters.accept_iff` checks literal weights,
alphabet sizes, accuracy logs, mass exhaustion, signed
frequencies and multiple active positions. `encode_iff`
characterizes every successful result, and `decode` gives its
dictionary. `choices` includes the raw-content alternative.
A private dictionary ID can be used without making a claim
about public registration.

Let D be the maximum of the three repeats, N the content
length and H the total number of entropy-description bytes.
After field-range and positivity checks the two policies give

| Policy | Requirement |
|---|---|
| RFC text | H ≥ max(0,D + 1 − 20 − N) |
| Inclusive content rule | D ≤ N |

`threshold` and `portable` prove these conditions. `freely`
justifies changing any spelling when all repeats fit the
content. Otherwise shortening metadata can invalidate the
dictionary. `parsed` proves the exact failure test assuming
valid component spellings and representable fields. `best`
filters first and then takes the least entropy length.
`minimal` and `success` apply to a supplied finite menu with
the same decoded tables. This is a linear pass over candidates
plus the costs of constructing and measuring the candidates.
A port can cache lengths. No global optimality over all
combinations of table descriptions is assumed.

### A rejected shortcut

`Dict.Example` uses an eight-byte content and repeats 94, 4,
8. The four-symbol Huffman book has a direct three-byte
description and a five-byte compressed one. All table meanings
agree. The entropy sizes are 66 and 68, but the required
floor is 67. `regression` proves the 96-byte dictionary
decodes and the 94-byte one fails. `recovered` proves the
selector retains the larger valid candidate. The inclusive
rule rejects both. This is a dictionary parsing counterexample.
A frame referring to it would separately need to prove actual
history availability. The [errata index](Data/Errata.tsv)
records 9266 as held for document update. Keep the profile
choice explicit.

## Why six bytes are necessary

A Huffman description supplies one fewer weight than its number
of symbol positions. Direct nibbles cover at most 128 explicit
weights. For 255 or 256 positions, compressed weights must
therefore carry at least 254 explicit weights. They use
[alternating FSE states](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.2.1.2).
The low bit cost of a frequent symbol means a naive one-bit
lower bound per weight is false.

For table size T define the credit of state i as
min(i + 1,T − 1). A zero-bit update strictly lowers this credit.
Indeed it must use the narrow part of the
[split geometry](FSE.md), with log width zero. Its destination
is the symbol's occurrence rank minus the number of wide
intervals. That number is positive, rank cannot exceed i, and
the frequency is at most T − 1. The destination is thus below
both i and T − 2. See `FSE.zeroStep`.

`Huffman.WeightBound.lanes` follows the two alternating
states separately. If N weights were emitted, there are
nonnegative integers a, b with a + b no larger than the
update bits and

    ceil(N/2) ≤ credit(first)  + (T − 1)a
    floor(N/2) ≤ credit(second) + (T − 1)b.

A paid transition can restore at most T − 1 units. The
terminal pair costs no update. Two payload bytes contain
at most 15 useful bits after the reverse marker. Subtract
two initial states. With log 5 there are at most five
remaining bits and N ≤ 187. With log 6 there are at most
three remaining bits and N ≤ 253. Both limits are attained
by complete books. `ShortWeight.lean` checks the exact five-byte
words. `belowSix` limits the symbol span to 254.

At least three payload bytes are thus needed for the last two
alphabet sizes, plus two or more bytes for a valid frequency
description and one length byte. `minimum` proves the resulting
six-byte lower bound. `flat` checks the matching description
`05 00 7e 00 62 04`. It describes all 256 literal symbols at
width eight. The FSE distribution is [−1,31] at log 5, exploiting
zero-bit updates. The [general dyadic training candidate](WeightBank.md)
used 40 bytes for this input. Keep it available for other
trees and budgets.

## A compact standard configuration

`Dict.make` uses the six-byte literal description and the
predefined sequence distributions serialized as actual FSE
descriptions. It sets repeats 1, 4 and 8. The entropy portion
is 6 + 14 + 29 + 20 = 69 bytes. Total overhead is exactly
89 bytes (`compact_length`), compared with 123 for the dyadic
candidate. `make_ok` applies to every nonzero 32-bit ID and
content of at least eight bytes under either repeat policy.
Use the checked `encode` path or validate these preconditions
before calling `make`. `smallest` fixes the sequence
descriptions and content and permits any competing literal
tree with 256 positions. This is a serialized size result.
It does not optimize dictionary content or the sum of
dictionary and future frame costs.

## Reproduction

```bash
set -euo pipefail
lake build DictStudy Pipe
lake exe DictStudy --oracle | cmp - Research/Data/DictionaryBound.csv
lake exe DictStudy --vectors .research-cache/dictout | cmp - Research/Data/DictionaryCases.csv
lake exe DictStudy --trees .research-cache/wtrees
for f in .research-cache/wtrees/*.zst
do
  zstd -qdc "$f" | cmp - "${f%.zst}.bin"
done
set -euo pipefail
export LC_ALL=C
p=.lake/build/bin/Pipe
r=.research-cache/dictout
{
echo 'dictionary,level,generated,decoded'
for path in "$r"/*-*.dict;do
  name=${path##*/}
  size=${name#*-}
  src="$r/source-${size%.dict}.bin"
  for level in 1 3 9 19;do
    if zstd -q -"$level" -D "$path" -c "$src" > "$path.$level.zst" 2> "$path.$level.log";then
       if "$p" zstd 1 4096 formatted "$path" < "$path.$level.zst" | cmp -s - "$src";then
           echo "$name,$level,yes,yes"
       else
           echo "$name,$level,yes,no"
       fi
    else echo "$name,$level,no,no"
    fi
  done
done
} | cmp - Research/Data/DictionaryCLI.csv
```

The [independent oracle](Data/DictionaryBound.csv) checks all
two-byte FSE words. At log 5 there were 664 spellings of 276
distributions, at log 6 there were 288 spellings of 158.
For each it maximizes emitted weights over every possible pair
of starting states and all available bit counts. The dynamic
program evaluates smaller remaining bit counts first, then
smaller sums of state indices. Every zero-bit child has smaller
index sum. It omits Huffman feasibility while maximizing, so
the numerical maxima are safe upper estimates independent of
the credit calculation. Separate witnesses prove tightness.

[Dictionary vectors](Data/DictionaryCases.csv) exercise both
repeat policies, field boundaries, all ten short and ordinary
fixtures, malformed IDs and the two-size counterexample.
The runner checks 50 ID/length combinations. The zero and
out-of-range controls fail. A Zstandard 1.5.7 CLI used the
ten dictionary fixtures at four settings and the one-byte
Lean pipe recovered all [40 reference outputs](Data/DictionaryCLI.csv).
The CLI independently decoded the six full-frame weight
witnesses in one- and four-stream forms. Successful provisioning
alone does not establish that a reference compressor chose to
reuse each table. Force that choice in a dedicated writer test.

## Handoff

Keep serialized lengths separate from the size of addressable
content. Check each repeat and ID before truncating to a field.
Validate total size after selecting entropy descriptions. Use
the compact constant only for the verified flat tree, and retain
the checked arbitrary-weight writer for other tables. A reader
must allow zero-bit transitions at the end of an entropy
stream. Requiring one physical bit per remaining symbol would
discard legal dictionaries.

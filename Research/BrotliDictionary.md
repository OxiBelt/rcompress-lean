# Handoff · Brotli dictionary and minimal context state

## Sources and reproduction

The immutable format data come from [RFC 7932 §7.1 and appendices A and B](https://www.rfc-editor.org/rfc/rfc7932.html).
The [data notice](../RCompress/Formats/Brotli/Data/LICENSE) accompanies
the extracted components. `ExtractRFC.lean` extracts the five byte sequences
from the official plain-text document and checks their published lengths
and CRC-32 values before generating any output. The dictionary and
transformation byte sequences use hex text, the small context tables
use generated Lean array literals. No external codec source is used.

```sh
mkdir -p .research-cache
curl -fLSs https://www.rfc-editor.org/rfc/rfc7932.txt -o .research-cache/rfc7932.txt
printf '%s  %s\n' 394abd1879e016f4eac89512c2acaf92f7b2d67feb8ab58b6b118c213be07146 \
  .research-cache/rfc7932.txt | sha256sum -c -
lake exe ExtractRFC .research-cache/rfc7932.txt --check
```

Use `--write` in place of `--check` for intentional regeneration.
`lake test` executes the independent loader checks without a network
connection after dependency installation.

| Sequence | Length in bytes | CRC-32 |
|---|---:|---|
| Dictionary | 122784 | 5136cb04 |
| Transform descriptions | 648 | 3d965f81 |
| Lut0 | 256 | 8e91efb7 |
| Lut1 | 256 | d01a32f4 |
| Lut2 | 256 | 0dd7a0d6 |

## Static dictionary

The namespace is `RCompress.Brotli`. The depth vector fixes the
population at each length. `dictionarySize` proves the offset recurrence
ends at the published byte count. `WordList.in_bounds` and
`WordList.slice` relate array extraction to exact list slicing.
`Dictionary.get_iff` proves mixed-radix inverse lookup. A word ID
is valid exactly below population times transform count
(`Dictionary.available`). `Standard.max_word` bounds the transformed
result by 37 bytes given a legal base length. The loaded standard
requires exactly 121 transformations with at most 13 added bytes.

`Rewrite.unit_bounds`, `units_length` and `Transform.bound` establish
progress and size for the case, shift and omission operations.
Do not implement Ferment as Unicode case conversion. A byte-level rule
changes specific positions, and an incomplete terminal unit stays
untouched. Standard and shared operation numbers are different. For
Shared Brotli shift operations, preserve the non-payload bits and apply
the specified 16-bit parameter with limited sign extension.
A short word can vanish under an omission. This matters when proving
termination of a command loop.

## Minimal literal context machine

Suppose the only queries are the four RFC literal contexts and the only
update is appending a byte. Let x be the newest byte, y the older one.
LSB6 and MSB6 together reconstruct x exactly. For fixed x the other
observations depend only on Lut1[y] and Lut2[y]. There are precisely
14 such pairs. A 12-bit representation stores x in the high eight bits
and the class of y in four low bits. On input z the next state is
16z + class(x). A precomputed 256-entry array suffices to classify x.

The stronger question is which histories are distinguishable. The
signature consists of x and the two nontrivial mode outputs.
`Context.same_modes` proves exact equivalence, and `same_future`
proves that equivalent histories remain indistinguishable after
arbitrary input. A lower bound follows by mapping every stored state
to its recovered signature. `Context.minimum` rules out any encoding
with fewer states than distinct signatures.

A direct kernel census exceeded a two-minute trial limit. The reduced
proof first verifies one representative per older-byte class. Only
the low two bits of Lut0[x] can mask distinctions in Lut1[y]. The
signed context always preserves the older signed class. The four
possible masks give 14, 11, 10 and 8 distinguishable histories per
row. Summing the classes over the actual Lut0 table gives exactly
**3,168**. `Context.census`, `needs_twelve` and `twelve_suffice`
are kernel proofs of the count, fixed-width lower bound and construction.
`cached_future` proves the cached update implements the same process.

A 16-bit history register may still be preferable for a single stream.
A 12-bit code does not save a byte when rounded to a whole number of
octets, and it needs a class lookup. Packed arrays of many contexts
are a more plausible use. Packing, unpacking and alignment need to be
charged. The lower bound assumes modes can be selected arbitrarily,
state alone must answer them, and no other data source is available.
An implementation already storing the previous bytes for LZ matching
can simply read them. These claims do not apply to the full LZ window.

## Experiments

Every base word and the last index for each supported length and
transform were checked. The first entry at length four is `time`.
The uncached census returned 3,168 signatures. A direct comparison
of the cached context function against the four original formulas
covered all 262,144 combinations of byte pairs and modes.

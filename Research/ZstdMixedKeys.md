# Self-delimiting Huffman validation keys

These are **internal keys**. Do not write them into a
Zstandard frame. A consumer already has the key convention,
but must be able to parse mixed four- and five-byte records
without an external tag per key.

## Two different optima

[ByteReserve](../RCompress/Core/ByteReserve.lean) proves a
capacity inequality for arbitrary byte words of two successive
lengths. A prefix-free representation of N classes with at least
S four-byte classes must have

```text
N + 255 S ≤ 2^40.
```

Pad each short key to five bytes with a zero. For each designated
short key add the other 255 extensions. All the resulting words
are distinct. This actual injection also covers representations
that assign the short words nonconsecutive byte patterns.

There are 43,439,245,624 decision classes. The maximum possible S
is **4,141,460,322**. [KeyCapacity](../RCompress/Prefix/KeyCapacity.lean)
proves the bound and a matching construction. The 138-leaf family
alone has 4,227,706,737 members. It is impossible to keep them all
short in one such code, even though they [fit a separate four-byte
rank space](ZstdActiveKeys.md). The second construction below
makes 137 the maximum guaranteed active alphabet size.

## Executable conventions

[ByteEscape](../RCompress/Core/ByteEscape.lean) writes ordinal
n under cutoff S. For n below S write n in four little-endian
bytes. Otherwise write `S + floor((n−S)/256)` in four bytes
and append the low byte of n−S. The first four bytes determine
whether to read a fifth. This word format has an exact parsing
theorem with arbitrary following bytes.

* **Lexicographic** uses the full rank, with S at its maximum.
  The one full table suffices. This maximizes how many signatures
  are short independently of their frequencies.
* **Active-first** uses S=4,091,348,697. Up to 137 active
  leaves encode in the budget-135 rank space. For any larger
  book encode S plus the ordinary rank in the full space.
  There is room for that entire second space without renumbering.
  On reading, reject a long rank when the decoded population
  could have used the short form. Pay for both tables.

[KeyRouting](../RCompress/Prefix/KeyRouting.lean) proves
length and canonical decoding of the latter.
[KeyPolicies](../RCompress/Prefix/KeyPolicies.lean) proves
lexicographic parsing and the exact active guarantee.
[KeyTraffic](../RCompress/Cost/KeyTraffic.lean) proves the sum
of encoded lengths and the midpoint-query bound.

## Costs and evidence

Run `lake exe ZMixedStudy`. The [interval samples](Data/ZMix.txt)
check 4,103 full ranks against both readers with a common suffix,
40,231 truncated prefixes and 406 redundant long spellings.
There are 393 lexicographic short and 406 active short samples.
The grid includes cutoff neighbors and the endpoints. It is
not a probability model.

Run `.lake/build/bin/ZMixedStudy .research-cache/corpus/*.bin`
for the [per-workload frontiers](Data/ZMix.csv). Each (input,
level) compares bytes for its fresh keys, bytes of shared tables
and midpoint price probes during inverse rank. These are
separate objectives. Ties survive. Shared bytes are charged once
to a design. The table below sums key traffic and probe counts
over 44 cases and counts how often a row survives within its
case.

| Policy | Key bytes | Shared bytes | Midpoint probes | Survives |
| --- | ---: | ---: | ---: | ---: |
| Seven-byte threshold row | 868 | 0 | 0 | 44 |
| Five-byte full rank | 620 | 57,050 | 4,837 | 43 |
| Lexicographic | 618 | 57,050 | 4,837 | 44 |
| Active-first | 529 | 80,299 | 4,830 | 39 |

The two bytes saved by lexicographic ordering are a negative
result for this input distribution. The active policy saved
91 relative to fixed ranks. Neither reduction pays for its
tables for a single pass over this collection. Zero price
probes says nothing about other work. Byte loads, fixed field
extraction, setup, branch costs and table residency are outside
the probe metric. The frontier therefore cannot predict CPU
throughput. There is no default recommendation to introduce
this representation into a future codec.

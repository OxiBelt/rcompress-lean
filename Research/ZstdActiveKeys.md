# The exact active alphabet threshold for a 32-bit key

The [direct-nibble subset](ZstdClasses.md) is defined by which
weight descriptions are possible. A validator sees only the
code boundaries. Sparse assignments can occupy many symbol slots
and have very few leaves. How much larger can the 32-bit family be?

## Characterization

[ActiveBook](../RCompress/Prefix/ActiveBook.lean) telescopes
the number of active leaves A over the canonical levels.
At each step there are twice the previous open population in
child positions. Every position left open at that level is
subtracted once and contributes twice at the next. The result is
`A = 2 + sum(profile)`. This remains exact when zeros occur in
the width array and the deepest active level is below eleven.

At most 129 active leaves is necessary and sufficient to have
the same boundary decisions as *some* directly representable
book. In particular, the direct table already supports all
such books. Keep the assignment of the original book for
actual decoding. Remapping literal values would be invalid.

[ActiveLimit](../RCompress/Prefix/ActiveLimit.lean) uses the
same counting theorem with the changed internal-node budgets.

| Maximum active leaves | Budget | Number of decision classes |
| ---: | ---: | ---: |
| 137 | 135 | 4,091,348,697 |
| 138 | 136 | 4,227,706,737 |
| 139 | 137 | 4,367,054,455 |

The kernel proves all three values. Monotonicity and the
injection lower bound rule out any 32-bit representation
preserving all decisions for a family containing every book
with at most 139 leaves. [ActiveDirectory](../RCompress/Prefix/ActiveDirectory.lean)
constructs the 138-leaf directory and proves restoration for
every valid book up to that limit. Use budget 136 and reject
unused keys starting at 4,227,706,737. The input book still
requires the underlying [wire validity checks](ZstdLiterals.md).

## Test protocol and interpretation

Run `lake exe ZActiveStudy` for the
[threshold results](Data/ZActive.csv). Each budget uses
1,032 ordinals including both ends. At budget 137 the
ordinals zero and 4,294,967,296 are distinct and reducing
them modulo a word produces a collision. The general lower
bound covers arbitrary alternatives to truncation.

With the [flat-key fixtures](ZstdFlatCounts.md), run
`.lake/build/bin/ZActiveStudy .research-cache/corpus/*.bin`
in a C-locale shell. [The per-frame results](Data/ZActiveCorpus.csv)
show the following.

* A slot-count test admits 60 of 124 fresh books to the
  direct family. The exact active test admits 87.
* Accepting up to 137 active leaves covers 91. Raising the
  limit to 138 did not add any on this corpus. Some books
  have up to 255 active leaves.
* Every selected compact engine agreed with the source on all
  2,048 eleven-bit lookahead values. The general proof also
  covers every shorter tail.

The data arrays for the 137, 138 and 139 limits measured
22,127, 22,400 and 22,706 bytes. Each has another 1,122
directory bytes. A family label, separate stream framing
or a self-delimiting key is necessary if a collection mixes
different rank spaces. Do not silently interpret a key under
a different budget. These fixed-width bounds assume that
the consumer already knows the family.

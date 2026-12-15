# Directory placement and actual packet semantics

## Wire application of the parsed result

For a [legal spelling](ContainerPlacedSpelling.md), define the
physical map using the actual inserted length. Source positions
before the gap remain fixed. Every position in the suffix gains
that length. `Transport.Fixed` requires the same map to preserve
each parsed source item, including the explicit internal references.
This is an identity condition on targets. A coincidentally identical
dictionary is not evidence of identical addressing.

[GapSemantics](../RCompress/Formats/Container/GapSemantics.lean) proves the prefix and suffix location laws, transports
the original execution and applies the
[continuation criterion](ContainerChannelCuts.md). `inserted`
reaches the guarded and unguarded packed decoder on arbitrary
partitions whenever the selected cap admits the chunks. `all`
removes the latter premise at the full wire cap. It preserves
the mapped resource and note positions and the exact returned
credit. `refusal` rules out a keep barrier at every cap even
when the reference target condition has failed.

Structural acceptance alone cannot replace the source execution
hypothesis. If the original run already fails, a permitted
target-preserving insertion still fails. An implementation can
validate source execution once, then use these equations to avoid
rerunning the decompressor per choice. The stored source and policy
must remain unchanged between checking and rendering.

## Tests

[NGapStudy](../NGapStudy.lean) tests both conventions, multiple extent spellings and four
credit limits on raw, continued, metadata, multipart, misordered and
missing-channel inputs. It splits readback around the directory.
Ten of 64 gaps are structurally unavailable. Among the remaining
648 checks the suite applies the full equation to 408 and the
barrier refusal to 192. The 48 other checks are marked separately
because their original target positions move. Reproduce [NGap](Data/NGap.csv)
with `lake exe NGapStudy | cmp - Research/Data/NGap.csv`.

# Every executable target-preserving placement

## Source contract

Assume a source of ordinary writable chunks and padding with a
successful parsed execution and finalization at the specified
credit, policy and dictionary environment. Keep the encoded
chunks fixed. For an already legal directory spelling, retaining
**the same reference targets** as well as successful extraction
at the full wire cap is equivalent to two tests.

1. The insertion position reaches the [reference threshold](ContainerSourceLimit.md).
2. The next nonpadding item does not [inherit its decoder](ContainerChannelCuts.md).

[SemanticGaps](../RCompress/Formats/Container/SemanticGaps.lean) calls this predicate `allowed`. Its `transfer` theorem gives
the exact relabeled archive and unchanged residual credit. `iff_exec`
gives the converse against actual packet decoding and fixed reference
identity. Successful decoding alone can be weaker. The proof permits
arbitrary packet splits and either early-check choice.

## Computing the mask

The reverse scan carries one bit through padding. A content item
overwrites it with its keep flag. The terminal boundary starts clear.
The threshold takes one source pass. The candidate and bit vectors
are aligned by the original gap ordinal before failed structural
positions are removed. `vector` and `filtering` prove exact list
agreement with individual evaluation. `layout` shows that selection
can still use the ordered scan.

For n chunks the mask uses n Boolean transitions, n+1 paired
tests at most and a positional comparison per structural candidate.
The reference scan inspects at most 16n references. The executable
lists store a linear mask. A port can carry the bit in the existing
reverse legal-gap cursor. Apply the filter before removing dominated
candidates.

## Checks

[NMaskStudy](../NMaskStudy.lean) compares three spellings on each of 164 structurally
eligible positions, testing direct target identity and the guarded
packet reader. In the 48-chunk case the 16 two-part streams allow
exactly the exterior and inter-stream gaps, totalling 17 under
each convention. The combined reference and continuation example
keeps three of seven. Reproduce [NMask](Data/NMask.csv) with `lake exe NMaskStudy | cmp - Research/Data/NMask.csv`.

# Optimal bit prices across all fixed-block spellings

## State the price set on bytes

For a fixed request, `Physical` in [JointBits](../RCompress/Formats/Deflate/JointBits.lean) relates a sequence
of bytes to its [independent grammar witness](DeflateJointWire.md)
and an admissible direct execution. The bit count excludes
padding. The issue witness is any permitted independent
operand rewriting and any legal direct partition. This
makes the optimization objective meaningful even for a
different serializer or high padding values.

`independent` proves that forgetting the emitted bytes and
keeping both costs gives precisely the joint coding objective.
The forward direction recovers the price from the syntax.
The reverse direction emits a canonical stream for an arbitrary
admitted parse. At full depth, `bit_frontier` identifies the
entire efficient set. `covers` provides a dominating returned
witness for every admitted physical choice.

At the full history allowance, every valid fixed spelling
has at least one legal schedule for positive width. The
projection onto minimum bits agrees with the independent
unrestricted token oracle, regardless of width or which
safe selector is used. `bits_minimum` is this scalar control.
It does not force one representative on ties.

## Evidence

[FBitsStudy](../FBitsStudy.lean) checks eight inputs at four widths against the
independent minimum, then varies **every** unused high bit
of every selected block. Of 1,146 resulting byte sequences,
1,107 differ from the writer's output for their label. All
decode at the exact source credit. Reproduce [FBits](Data/FBits.csv) with
`lake exe FBitsStudy | cmp - Research/Data/FBits.csv`. Multiplicity counts distinct input, width and plan
instances, so identical bytes may be checked more than once.

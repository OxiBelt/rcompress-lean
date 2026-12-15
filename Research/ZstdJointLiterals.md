# Closing deferred literal counts on whole paths

## The open sequence

A literal increases the outstanding count when there is a
match to its right. With no match to its right the byte
belongs to the trailing literal residue and changes no
sequence state. At a copy, resolve the open literal charge
at zero additional literals. Take its closed class as the
successor for the [split transition](ZstdJointSplit.md).
Initialize the new open count to zero. The offset value for
the present explicit-distance profile is d+3.

`exact` in [DeferredLiterals](../RCompress/Formats/Zstd/Joint/DeferredLiterals.lean) quantifies over any additional pending
count p supplied by the prefix, so the literal induction
can increment p. The proof preserves the complete
[sequence summary](../RCompress/Formats/Zstd/Sizing.lean),
including the empty suffix. `score` adds eight bits per
literal byte and seventeen initial state bits precisely
when there is a nonempty sequence section. This bit
objective is distinct from packed payload size.

## Evidence

[ZFoldStudy](../ZFoldStudy.lean) probes 54 generated token streams with ten pending
counts apiece, including 127 and 128 sequences. The test
compares both the quotient and actual encoder-chain state
projection and variable-bit length on the 480 nonempty
cases. The generated streams contain 39,179 tokens in total.
They are synthetic sequence pricing cases. Physical history
and full block limits require separate validation.
Reproduce [ZFold](Data/ZFold.csv) with `lake exe ZFoldStudy | cmp - Research/Data/ZFold.csv`.

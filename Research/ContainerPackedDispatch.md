# Carrying the field register into the chunk body

## Retention rule

In [PackedDispatch](../RCompress/Formats/Container/PackedDispatch.lean), `State.length` carries the partial digit register.
`State.body` carries a completed 64-bit word. The layouts still hold
the header debt required for directory checking. They no longer
hold a second variable-length list just to remember the current
size field. On the first call a low digit may go straight to the
body. During delivery the remaining count comes from the segment
state. The terminal field is used only on commit.

`transition` proves preservation of the relation for every byte and
every ready state. On a header decision, `chosen` uses the admitted
word and disjoint pending band. On a body decision, `mirror` reconstructs
the exact raw spelling if needed for the original action. This includes
a completed length that uses redundant groups. `offers` preserves the
relation for any input segment, even one that will eventually fail.
`finish` recovers the semantics of the original bounded chunk fold.
Assume the register belongs to this run, or validate the checkpoint
and the other state invariants before resuming.

## Cost and experiment

One 64-bit register can occupy more space than a very short spelling.
It removes the length-dependent storage object, with an extra leading
bit decode and possibly up to nine octets of expansion at commit.
These are logical occupancy and work costs. Layout, pointer size,
reference counts and caching may change a native comparison. A future
implementation should keep the length in a register and expand only
at a consumer that needs the original bytes. A consumer needing only
the header extent can read it from the leading position.

[JPackedStudy](../JPackedStudy.lean) compares projections after every byte and checks body admission.
A first prediction of n−1 live body cuts missed the cut just **after**
the length field. A successful nonempty body of n bytes contributes n
such cuts, while the maximum retained partial body is n−1 bytes. A
zero-length body commits immediately. Tightening the cap below n
avoids all body cuts. The byte-cut sum in [JPacked](Data/JPacked.csv) counts the same memory
at successive times. It is neither a peak nor a count of allocations.
Reproduce with `lake exe JPackedStudy | cmp - Research/Data/JPacked.csv`.

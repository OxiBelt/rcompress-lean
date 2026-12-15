# Optimal stored-byte and issue frontiers

The shared [projection lemma](../RCompress/Algorithms/Waves/PriceProjection.lean) applies to any two-coordinate witness set with a complete lower cover.

## Preserve all choices through a change of units

Increasing bit length never decreases its ceiling in bytes.
Thus every physical spelling is still covered by some
[bit-level survivor](DeflateJointBits.md) after applying
⌈bits/8⌉ to both. Conversely every projected survivor
has the claimed stored length by [the size proof](DeflateJointWire.md).
The projection need not preserve strict inequalities.
If two plans now take equal space, the one needing more
issues ceases to be efficient. Prune a second time.

`Project.exact` in [JointBytes](../RCompress/Formats/Deflate/JointBytes.lean) handles any list with valid prices
and a covering property, and `byte_frontier` applies it to
the fixed grammar. `bytes_le` compares an arbitrary valid
fixed stream to an actual returned block at full window.
`optimal_length` proves agreement with the existing
unrestricted byte optimum. A smaller allowed history can
exclude a valid fixed stream. In that case the comparison
ranges only over encodings with a legal program under the cap.

## Controls

[FBytesStudy](../FBytesStudy.lean) checks every binary input through length nine
at six issue widths. For each enumerated path the reference
uses the actual length of the packed block and the length
of its reconstructed task list. There are 28,866 such
observations across 6,138 cases. The frontier shrinks from
7,684 bit-efficient points to 7,602 byte-efficient points.
82 workloads change. All returned blocks decode back to
the requested bytes. Reproduce [FBytes](Data/FBytes.csv) with `lake exe FBytesStudy | cmp - Research/Data/FBytes.csv`.

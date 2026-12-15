# Replacing equal spans of padding

Replacing a run of short pads by a single chunk
changes the chunk list. A proof about a reader must
specify which observations survive. [PaddingReplace](../RCompress/Formats/Container/PaddingReplace.lean) defines a
law for handlers. Each padding chunk has the same
partial effect on the state regardless of its
address and length. Applying that effect twice
equals applying it once.

## Compositional law

The front-chunk theorem runs one admitted encoded
chunk before arbitrary remaining bytes. The next
cursor advances by its exact wire length. For a
nonempty concatenation of padding chunks, induction
therefore reduces all handler calls to a single
effect. Equal total length then gives the same
continuation result for every suffix. The proof
also allows an earlier writable and admitted
chunk to be prepended to both sides.

The actual extraction sink satisfies this law.
A padding chunk leaves the archive machine and
credit unchanged. For the layout state, the order
and directory obligations are unchanged. A strict
footer policy can invalidate a finished footer on
the first pad. A more permissive policy allows it.
Repeated application adds no new effect in either
case. This explains why the theorem replaces two
**nonempty** runs. It does not simply delete the
last pad. Readers exposing the original chunk
sequence are outside the law.

## Costs and cap counterexample

The new representation can save handler calls.
It still checks the bytes, and a buffered reader
may need a larger active payload. Use the
[width selector](ContainerPaddingBudget.md) or
keep the original when the limit would be exceeded.

[PSwapStudy](../PSwapStudy.lean) compares repeated zero-length chunks and
one exact-size pad at 18 spans through 16,387 bytes.
It varies both conventions, footer policy, credit,
packet boundaries and malformed tails. The 648
before-directory and 72 after-footer cases agree
at the full limit, including failures and remaining
credit. With a cap of 48, 48 of the 72 separate
budget tests disagree. The long replacement can
be refused while every original pad fits.

Replay [PSwap](Data/PSwap.csv) with `lake exe PSwapStudy | cmp - Research/Data/PSwap.csv`.

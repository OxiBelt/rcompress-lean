# Handoff · LZ semantics and bounded reference replay

## Problem

Copy instructions may read bytes produced by the same instruction. A
snapshot of the source slice of length `n` is unavailable when `n > d`.
For example, copying seven bytes at distance two after bytes 1, 2 must
produce 1, 2, 1, 2, 1, 2, 1.

In namespace `RCompress.LZ`, `Copy h d a` requires a positive distance
within the prior history, and equality of byte `i` of the completed
fragment with byte `|h| - d + i` of the concatenated history and fragment.
The latter index is always earlier than the byte being defined. Neither
scalar nor vector execution is assumed. `Step` adds a literal case and
bounds. `Expands` concatenates fragments and threads the complete history.
Length zero is forbidden for copy tokens even when the configured minimum
is zero. A literal always represents one byte.

## Theorems and implementation

- `copy_cons` strips a byte and moves it into history, preserving the
  relation on the tail. `scalar_spec` and `Copy.unique` give both directions.
  `step?` checks the distance before entering scalar replay.
- `decode_iff` proves soundness and completeness. `Expands.unique` gives
  determinism. `literal_roundtrip` establishes a fallback for any input.
- `copy_retain` and `step_retain` show that keeping only the last window
  suffices. The identity `retain_append` allows this truncation at every
  token boundary, including after a large initial dictionary.
- `feed_iff` characterizes successful chunks exactly, including their final
  state. `feed_append` covers every token split, empty chunks and the first
  error. The composition discards the accumulated return value on error.
  Bytes already delivered to an external consumer cannot be rolled back.
- `feed_bounds` establishes residual credit and retained-history size.
  `Expands.progress` and `Expands.bound` bound a successful output between
  the token count and that count times `max 1 maxLength`.

## Cost and limitations

The measured semantics of `work` count one dispatch per attempted token
and one emission per successful byte. For output budget k, `work_bound`
gives at most 2k + 1 even on failure. A successful call costs exactly the
token count plus output size by `work_success`. The error precedence is
budget first, then invalid token. The implementation checks credit before
expansion.

A caller can retain just the state after each successful chunk. Inside a
scalar copy the list grows to at most the retained history plus that
token's length. This executable baseline repeatedly traverses and appends
lists, costing up to quadratic list work in the length of a long copy.
It also materializes the returned output and uses recursion proportional
to the chunk's token count and longest copy. The event bound is not a
bound of 2k + 1 Lean instructions or bytes of heap.

Future implementations can use a ring buffer if they prove the logical
suffix invariant and preserve reads across wraparound. Keep distance
validation, credit checks and overlap semantics separate from format
decoding. Dictionary identifiers, bitstream validity, frame limits and
streaming splits inside a token require additional refinements.

Run `lake test` to exercise all token splits of a mixed stream, missing and
excessive distance, zero and oversized length, exact window, output limit,
limit precedence, and a length-258 run.

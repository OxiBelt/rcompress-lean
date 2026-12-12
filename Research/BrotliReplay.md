# Handoff · Brotli command execution and progress

`RCompress.Brotli` connects the [command grammar](BrotliCommands.md),
[static words](BrotliDictionary.md) and indexed LZ history. The
relations follow [RFC 7932 §§8–10](https://www.rfc-editor.org/rfc/rfc7932.html)
and [RFC 9841 §3](https://www.rfc-editor.org/rfc/rfc9841.html).

## Reference dispatch

Let M be the smaller of the output size and the current window, L the
length of the supplied shared LZ dictionary and d a positive distance.
The three possible sources are disjoint.

1. For d ≤ M, append the requested number of bytes using the verified
   overlap-safe array recurrence.
2. For M < d ≤ M + L, put j = d − M. Start j bytes from the end of
   the dictionary. Append at most j bytes. If the copy spills, the
   original distance now addresses the first byte of the chronological
   window. `dictionary_reach` proves that index and
   `dictionary_replay` covers the overlapping continuation.
3. Otherwise use mixed-radix word ID d − M − L − 1. Select the
   context's preferred dictionary first when configured, then the
   rest in their original order. Subtract the capacity of each
   exhausted dictionary. `lookup_iff` certifies the lookup relation.

Only the first two cases can push a recent offset and symbol zero
never pushes. The third case charges actual transformed bytes. Check
the credit before copying any long ordinary or shared reference.
`copy_iff` covers each branch, including failure and the final cache.
The reference keeps a whole output array. The logical reach bound
alone is not a physical allocation bound.

## Instruction and termination

`literals_count` proves the insertion count and `insertion_gate`
states exactly when the distance and copy are omitted. A final
insertion filling the block ignores the copy part. The reader
selects trees after any necessary category switch. Each produced
literal advances the context for the next one.

A dictionary omission may emit nothing, while singleton prefix
codes consume no bits. Requiring every command to produce a byte
would discard legal finite executions. Instead use the lexicographic
measure

1. remaining output credit plus remaining input bits,
2. remaining command and distance block counters added together.

A switch cannot be silent because its block-count band has positive
extra width. `unchanged` proves that a zero-bit, zero-output step
either decreases the second component or leaves all observable state
unchanged. The evaluator rejects a fixed point. The independent
inductive `Body` relation contains no fixed-point check and no step
budget. `Body.complete` uses the induction hypothesis for the unchanged
state to eliminate that redundant step. `run_iff` therefore covers every
finite result. `Body.size` proves exact regenerated size.
`compressed_iff` includes the context and codebook metadata.

In a streaming implementation keep recent distances across meta-blocks,
reset all three category states at each new compressed meta-block,
and distinguish a stale state from a finite countdown. Avoid measuring
the entire remaining bit list on each command. The reference delays
that comparison until neither output nor a counter advances. A long
silent countdown remains expensive and motivates a future bulk-skip
proof. Termination by itself is not a throughput result.

## Checks

`lake test` covers a final literal-only instruction, distance-one
overlap, output excess, an ordinary static word with no cache update,
and a shared copy crossing from the dictionary to the window and
then to newly generated output. A custom two-word dictionary has
an operation that removes all four bytes. A singleton self-loop is
rejected. Finite countdowns of 1, 2, 31 and 2,048 such commands
followed by a switch and a literal are accepted, with the expected
unread bit. These are compressed-body checks. Full stream header and
padding obligations remain separate.

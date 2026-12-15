# Updating the combined field register in place

## Transition rule

[VarintRelay](../RCompress/Formats/Container/VarintRelay.lean) implements a scalar reader whose saved state fits the
[joint 64-bit representation](ContainerVarintUnion.md). From an admitted
pending code, take the low 57 bits. Insert a terminating octet with its
high bit set and return the resulting word directly. For a continuation,
reject when the old sentinel is already at bit 56. Otherwise insert the
octet and bias the new pending word. The two branches can share a digit
insertion because both use the octet with its high bit set. A result
with no more pending work stops before accessing the next byte.

The fixed register suffices through the entire field. A caller can ask
for the value, materialize the original bytes on demand, or keep the
terminal word until a header comparison. There is no need to collect a
reverse list of length octets. This claim excludes the backing input,
the unconsumed suffix, and the final destination of any requested echo.

## Proof boundary

`move` is a one-step simulation against the independent byte-list
machine. `trace` preserves the exact status, residual and number of
transfers. `accepts` relates terminal words to the field grammar.
`overflow` treats nine continuation octets followed by any suffix.
`nine` accounts for all consumed and unread bytes. `regroup` equates
an arbitrary partition with the flattened input, including empty
packets. The executable list model appends the residual to the tail
of the packet list on termination. A port should return a borrowed
suffix and the remaining packet iterator. The nine-call bound counts
transfers, excluding list construction and packet scheduling.

`reachable` and `checkpoints` supply the converse needed for the exact
state count. Feed a complete spelling, a high prefix, or nine high
octets to construct the three kinds of state. A word passes the
external validator exactly when some input reaches it with no
remaining bytes. This does not make all states live inside every
application profile. A value-only consumer with an external length
oracle can have a different optimum.

[JRelayStudy](../JRelayStudy.lean) varies every possible next byte at each permitted pending
extent, with and without a suffix. It checks the exact scalar trace
and packetizes at every cut using extra empty packets. The rejection
at seven initial digits can result from the next **two** continuation
digits. [JRelay](Data/JRelay.csv) retains these cases. Reproduce with `lake exe JRelayStudy | cmp - Research/Data/JRelay.csv`.

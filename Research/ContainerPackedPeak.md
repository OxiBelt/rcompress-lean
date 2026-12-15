# The full packed chunk envelope

## Field and body composition

[PackedPeak](../RCompress/Formats/Container/PackedPeak.lean) separates host-specific operations from the byte grammar.
`LengthGate` keeps a fixed charge during continuation digits and
allows the last low digit to start a body or commit immediately.
`LengthGate.field` proves the complete open-right cost by decomposing
the legal input, without shortening redundant zero groups. The
packed instance uses the direct register transfer. It combines
the [segment](ContainerSegmentPeak.md) and
[body](ContainerBodyPeak.md) results.

For any actual length spelling, payload and successful bounded
transition, `Pressure.complete` returns the exact next cursor and
closed peak. Its hypotheses are the chunk byte relation, a body
limit and success of the original abstract handler. No assumed match
between the estimated and measured peak is needed.

## A subtle effect of width

Suppose the body contains a plain raw resource of size d. The
three-byte content header makes the interrupted cost d+2 for a
first chunk. The origin of this term is the last byte being
committed in place. In the compact profile no entry remains. In the
extended profile the outgoing queue contains the three-byte header
and the complete length field of width w. The closed result there
is max(d+2,w+3). Therefore replacing the length field with a fixed
register does **not** make pressure invariant under redundant
spellings. The width can still change the required commitment.

[KFieldStudy](../KFieldStudy.lean) checks this against the bytes and the destination of
the original handler. The 176 cases in [KField](Data/KField.csv) include d = 0
and the shortest-field change at body length 128. These local
observations are taken at wire chunk boundaries. A complete archive
may later require an index and footer. Reproduce with `lake exe KFieldStudy | cmp - Research/Data/KField.csv`.

In a port, keep a distinction between a transient length register and
a durable header. Charge the transferred bytes to the latter only
when an entry is recorded. Changing the wire spelling during such a
transfer breaks the directory echo. The argument assumes no retained
copies of the register's previous contents.

# Extract resources directly from Shared Brotli packets

[PacketExecution](../RCompress/Formats/Container/PacketExecution.lean)
uses the original [resource transition](../RCompress/Formats/Container/Execute.lean)
as a consumer behind the [validated sink](ContainerValidatedSink.md).
The state is a resource machine with a remaining credit counter.
Each completed chunk arrives once with its absolute offset.
A malformed layout or failed resource operation prevents
successful close. The final check includes the compressed
channel state and agreement of the repeated metadata series.

## Contract

`Extraction.decode` takes a policy, the normative Brotli
tables, decoded-byte credit, maximum encoded chunk body size
and a list of packets. It returns the archive and remaining
decoded-byte credit on success. `accepted` proves a two-way
specification with independent structure, per-chunk size
admission, the inductive execution trace and final export.
The archive volume and visible bytes both fit the supplied
credit. Projecting the archive at the full body cap agrees
with batch `extract`, including all refusals and every cut.

The packet list is folded directly by the byte consumer.
Flattening appears in the reference and theorem statements.
A port should keep the phase and cursor between input
buffers, invoke the per-chunk transition only upon complete
delivery, and publish the export only on explicit close.
The two limits have different units. Increasing the decoded
budget cannot make an oversized encoded chunk fit its cap.

This fusion avoids materializing all encoded chunks before
execution. It can still retain substantial decoded state,
the current encoded body, hidden resources and directory
rows. A malformed late footer can invalidate a long prefix
of successful work. Treat output as tentative until the
layout and resource close operations both succeed.

## Checks

[LExecStudy](../LExecStudy.lean) compares with the complete
extractor and the independently parsed per-body cap. It
includes raw resources, a continued interrupted stream,
sibling resources on one stream, a hidden dictionary,
early and interior directories, invalid copied headers,
annotations and an explicit checksum key. All 6,984 cuts
and 152 singleton-packet trials agreed. The full tests
accepted 104 cases. At body cap eight, 704 cuts accepted.
The dictionary fixture consumed 124 bytes of 4,096 credit.
The annotated fixture consumed 56 with its key and failed
without that key. These are Lean comparisons against the
batch semantics. There is no external container
interoperability claim.

Replay [the results](Data/LExec.csv) with
`lake exe LExecStudy | cmp - Research/Data/LExec.csv`.

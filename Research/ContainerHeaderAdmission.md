# Reject impossible future directory rows

A fully parsed directory may already make successful
matching of its remaining rows impossible. [HeaderAdmission](../RCompress/Formats/Container/HeaderAdmission.lean)
checks the unfulfilled suffix of the queue before
reading the future resource bodies. It runs on
directory completion only. Leaving a compatible
queue in place does not authorize publication.

## A realizability test

Start at the physical end of the directory. At each
promised entry require a pointer at or beyond the
cursor. Parse the exact copied length field and
the entire remaining resource header. Reject if
the header is longer than the declared chunk body
or that body exceeds the configured cap. Advance
to the pointer plus the **actual** number of length
bytes and the declared size. This includes payload
that has not yet arrived. Merely checking the
copied header length would miss overlaps.

The necessity proof follows any valid sequence
of chunks with admitted payloads. The converse
constructs each advertised header and a payload of
the necessary length. It fills address gaps with
padding in the accepted reader grammar. This is
an existence argument and does not require a port
to allocate synthetic inputs or emit repeated
short pads. The result concerns syntax. Resource
order, dictionaries, checksums and successful
decompression impose further requirements.

The independent layout and extraction proofs show
that any successful continuation must have exactly
these pending entries. A guard failure therefore
precludes success on every future suffix.
`equivalent` transfers this to the guarded packet
decoder, including unused output credit.

## Costs and checks

Traverse the remaining rows once after the
directory. The check reads the copied headers
and can duplicate later parsing work on valid
files. It does not inspect future payload bytes.
Use checked position addition and bound iteration
by actual rows. Keep the unguarded streamed path
among the choices when early rejection is unlikely
to offset the additional scan.

[QGuardStudy](../QGuardStudy.lean) varies six resource counts, two conventions
and three caps. Of 324 inputs, 220 survive the
ordinary initial directory step. The guard catches
172 before later chunks arrive. Twenty-four still
fail later, including a syntactically feasible
visibility change. All 24 successful cases agree
with the ordinary driver, as do the failures.

Replay [QGuard](Data/QGuard.csv) with `lake exe QGuardStudy | cmp - Research/Data/QGuard.csv`.

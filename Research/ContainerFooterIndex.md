# A 28-byte footer probe for Shared Brotli

## Contract

Given a resident file, determine whether it ends with a
complete footer chunk according to [the framing grammar](ContainerWire.md).
If so return both footer values and the byte length of
that chunk, including its original length field. The rest
of the input can be arbitrary.

[FooterTail](../RCompress/Formats/Container/FooterTail.lean)
defines this condition by existence of a suffix accepted
by the ordinary chunk relation. A type byte, two reversed
varints of one through nine bytes each and one forward
length field give a total of 4 through 28 bytes.

[FooterRead](../RCompress/Formats/Container/FooterRead.lean)
runs the varint decoder twice from the end, reads type
10 and uses the sum of the consumed widths plus one to
[recover the outer length](BackwardLength.md). Its
`exact` theorem uses the independent forward syntax in
both directions. The values and the full length are
unique for every input, even if the bytes preceding
the candidate are unrelated to the container format.

[FooterProbe](../RCompress/Algorithms/FooterProbe.lean)
proves equivalence on the final 28 bytes and implements
an array slice clipped at the start of a short file.
`Footer.locateEnd` uses O(1) storage and work in the
file length given constant-time indexing. The slice and
reversal cover at most 28 bytes. A backward cursor can
avoid the temporary copy in a port.

## Boundaries and checks

A local suffix match does not verify the file signature,
flags, chunk boundaries, declared file size or referenced
directory. A payload could itself end in this pattern.
Check those obligations separately. A profile allowing
padding *after* the footer cannot rely on a bounded suffix
without more information. Keep the [footer convention](ContainerLayout.md)
explicit given the conflicting bit-two rules.

Run `lake exe CFooterStudy`. For each triple of legal
varint widths the test uses zeros, both maximum values
and a fixed pair. It prepends unrelated bytes, then tries
each high-bit change in the footer. The independent
oracle attempts ordinary chunk parsing at every suffix
position. [All 2,187 controls](Data/CFooter.csv) matched.
All 34,992 changed words lacked a valid footer suffix.
This is a result on the stated mutation family, not a
general error-detection guarantee.

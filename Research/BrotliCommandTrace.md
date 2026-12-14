# Measure resolved Brotli sites while interpreting commands

## Observation versus execution

[AddressBody](../RCompress/Formats/Brotli/AddressBody.lean)
annotates the independent finite command relation with the
resolved sites. Its erasure is the existing body relation.
At a copied instruction, take the position after inserting the
literals and the actual distance after recent substitution.
A final instruction completed by insertion contributes no
site. Neither the count in the distance alphabet nor the
encoded symbol gives this measurement on its own.

[AddressAudit](../RCompress/Formats/Brotli/AddressAudit.lean)
threads a running maximum of the smaller of these two numbers.
The evaluator still parses the original command, performs the
same size and credit checks and hands off the history before
the copy. It updates the maximum in the tail call. The progress
test and lexicographic termination order do not include the
summary. A state change in monitoring must never make a silent
decoder loop acceptable. See the [original termination
argument](BrotliReplay.md) and
[RFC 7932 §10](https://www.rfc-editor.org/rfc/rfc7932#section-10).

[AddressSound](../RCompress/Formats/Brotli/AddressSound.lean)
proves every successful observation has a trace reaching the
same output and unread suffix, and the returned value is
the maximum of its input summary and that trace's bound.
Erasing the value gives exactly the original interpreter
even on rejection. The theorem
[on window changes](BrotliAddresses.md) now applies at each
instruction, giving complete history and recent-offset
preservation for every address-compatible window.

[AddressCoding](../RCompress/Formats/Brotli/AddressCoding.lean)
includes the coding header. The distance-alphabet flag is
unchanged. Transfer preserves the entire compressed payload
bit string and parser endpoint. Changing the width of WBITS
can still require alignment repair at the meta-block level.

## Costs and negatives

For each interpreted command, charge one reference test and
at most one addition, minimum and maximum. The additional
logical state is one natural number bounded by the greater
of the initial summary and the final history length. The site
list exists in the proof. The executable does not store that
list. The reference interpreter retains a complete output
array, which is separate. Silent commands may emit no bytes,
so the number of observations cannot be bounded just by the
regenerated length.

`lake exe BAuditStudy` reproduces the
[command results](Data/BAudit.csv), exercising overlap,
history-prefix changes, ordinary dictionary transforms,
unused terminal bits, truncated streams and both a silent
fixed point and finite countdowns of 1 through 2,048 commands.

A first harness assumed a four-byte static reference would
produce four bytes. That is false. The corrected harness
obtains both expected content and regenerated length from
the independent copy action before declaring the meta-block
size. Of 2,016 nominal four-byte cases, 324 needed an adjusted
count. Every truncated case was rejected. Of 14,112 candidate
transfers, 11,244 preserve the exact address and all those
agreed with the baseline result. Among the others 2,858
changed acceptance or the complete result. Ten coincided
despite an address change. This reinforces the distinction
between structural and data-dependent substitution.

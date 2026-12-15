# Store independent choices in empty resource offsets

Can a sequential reader validate an arbitrarily long prefix
with just a cursor and the output allowance? A useful test
family makes all of those numbers equal and varies only
the information the later directory will demand.

For k ≥ 1 and a digit i with 0 ≤ i < k, write i one-byte
padding chunks, one complete raw empty resource, then
k−1−i more padding chunks. A padding chunk here is just
a length byte zero. The empty resource has bytes
`03 02 00 00`. Each region occupies k+3 encoded bytes.
Its decoded content is empty. For n regions after the
five signature and flag bytes, the total is

    P = 5 + (k+3)n.

The pointer of region j, from zero, is

    5 + (k+3)j + digit[j].

[DirectoryGaps](../RCompress/Formats/Container/DirectoryGaps.lean)
derives these equations from the actual writers and locator.
The erasure lemma preserves observations that ignore padding
while accounting for the change of absolute cursor. Each
resource contributes the same four copied bytes. There are
no original directory, footer or repeat events, and erasing
padding gives a sequence of whole resources. Equality of
the expected directory entries implies equality of every
digit by cancellation of the common base. The construction
works symbolically at arbitrary list lengths. The next step
will enforce the numerical caps needed to complete an archive.

## Verification and applicability

[LGapStudy](../LGapStudy.lean) enumerates parameter pairs
with at most 4,096 vectors in each tested grid. It requires
the original parser to accept every prefix syntactically,
checks exact lengths and zero declared charge and counts
distinct byte strings and pointer sequences. All 9,489
prefixes in the 33 grids gave the intended number of
distinct encodings per grid. These prefixes do not yet
contain the required final footer. Replay
[the table](Data/LGap.csv) with
`lake exe LGapStudy | cmp - Research/Data/LGap.csv`.

This is a test family for retention. An implementation can
compute the offsets in a single pass with one running base.
Absolute cursor equality, resource counts and availability
of identical raw headers are insufficient as substitutes
for the offset sequence. The proof so far establishes the
differences in the directory, leaving the actual reader's
acceptance distinction to a separate suffix theorem.

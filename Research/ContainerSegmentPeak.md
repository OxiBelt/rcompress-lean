# The last byte changes the peak

## Segment law

The [cut oracle](ContainerArchiveProfile.md) had two ways to close a
measurement interval. [SegmentPeak](../RCompress/Formats/Container/SegmentPeak.lean) uses the open-right variant to keep a final
commit inside a packet reader from interfering with the payload
measurement. An embedded countdown with n more bytes **after** the
next one behaves like its inner reader for the first n transitions.
It is free to replace the last step. `Segment.proper` transports the
inner cursor for any shorter prefix and `Segment.same` transports
the precommit peak. `Segment.exact` adds the cost at the actual
host destination, once. These statements hold if the last transition
changes representation. They do not charge a transient inner state
that is never externally visible.

## Route-specific costs

Let h be the pending header volume. A positive padding body keeps h
regardless of length. This also holds on the successful prefixes of
a zero run followed by an invalid padding digit. An ordinary body of
length n has precommit maximum h+n−1, since that route collects the raw
bytes and parses only at the end. A zero-length segment has no open
state.

For a directory the entry queue first drains and then a promise queue
grows. The comparison view is borrowed from a pending header. A newly
received header octet belongs to the promise queue exactly once. On a
successful directory read, the maximum including the outgoing queue
is the maximum of the incoming and outgoing volumes. The last copied
octet can be absent from the precommit maximum. A later check must still
establish that the host accepts and retains this particular queue.

## Checks and handoff

[KSegStudy](../KSegStudy.lean) varies the number and sizes of advertised rows with different
prefix splits. It also runs an equally long padding and ordinary segment
through the open-right cost calculation. Those controls test allocation
before the final parse, without claiming a valid completed ordinary
record. The 256-row case with 128 prior entries in [KSeg](Data/KSeg.csv) separates
both endpoints from the precommit maximum. Reproduce with `lake exe KSegStudy | cmp - Research/Data/KSeg.csv`.

A planner with the two volumes and the length available uses a bounded
number of comparisons and additions per segment. In a future port,
count the committed state separately and do not charge the last byte
twice. Processing the segment still requires inspecting its bytes.

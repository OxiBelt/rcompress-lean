# A scalar peak formula for each accepted body

## A charge for interrupted work

Let L and R be the amounts owed before and after a chunk. Let n be
its payload length. For an ordinary resource, metadata or footer put

    X = max(0, n − 1).

For a directory or padding put X = 0. The joint local maximum is

    max(L + X, R).

[BodyPeak](../RCompress/Formats/Container/BodyPeak.lean) proves `exact` for every body satisfying the byte relation
and every accepted layout transition. X is an algebraic contribution
to the closed maximum. For a directory it does not describe the
contents of each intermediate state. Midway through the directory
the actual headers can exceed L. The [segment law](ContainerSegmentPeak.md)
controls them by the larger endpoint.

## Why the hypotheses matter

`control` extracts the layout decision from an actual archive step.
The compact profile cannot commit a directory. The extended profile
reconciles it and carries the new promises in the accepted state.
`promise` identifies that queue with the closing result of the row
consumer, which lets the endpoint theorem apply. A resource follows
the ordinary branch because a parsed header begins with a kind from
one through eight. An empty padding body has no interior cut but
still observes both endpoints.

A port that knows the two header amounts and chunk metadata can
evaluate this formula in constant word operations with checked
addition. It cannot treat the pending count as an arbitrary guess,
skip body validation, or infer a bound on decoded resource memory.

## Evidence

[KBodyStudy](../KBodyStudy.lean) tries all gaps for 15 sources including long payloads, short
records and interleaved padding. It replays the wire, recovers both
layouts and checks the open-right peak directly. All 251 placements
are admitted. On 1,576 of 8,832 chunks the outgoing state is strictly
larger than the starting and interrupted states. A calculation that
considers only the interrupted body misses those local peaks. The
experiment uses canonical output. The proof accepts any body spelling
meeting the stated relation.

Reproduce [KBody](Data/KBody.csv) with `lake exe KBodyStudy | cmp - Research/Data/KBody.csv`.

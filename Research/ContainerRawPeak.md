# Isolating byte savings from fixed register costs

## Controlled comparison

[RawPeak](../RCompress/Formats/Container/RawPeak.lean) provides two measurements of the same buffered transition
sequence. In one, `Buffered.agrees` identifies the observed value with
the [old ledger](ContainerArchiveProfile.md). In the other, ignore only
the active size spelling, as if held in a fixed register. Keep the
original charges on all durable headers. This second measurement is a
counterfactual accounting change. The [packed code](ContainerPackedArchive.md)
is the executable reader that actually uses a register.

For incoming and outgoing charges L and R, all candidates have cost

    max(L+D,R).

For a zero-length body, D is always zero. Otherwise with length field w
and body length n, the existing reader takes D = w+n−1, the adjusted
reader takes n−1, and the packed reader takes n−1 only for ordinary
content and footer chunks. The pocket proof follows the precise
countdown of the old scanner. The [common length lemma](ContainerPackedPeak.md)
supplies the same treatment of high digits and zero-length bodies.

`comparison` orders the three local costs. `strict` shows a strict
improvement requires a reduction in D and R strictly below the old
L+D. The replacement can save less than D changes. Adding local
savings across chunks does not compute a difference of peak costs.

## Evidence and application

[KRawStudy](../KRawStudy.lean) replays padding, content and an index across all field
widths able to carry each body. The large padding case with a
nine-byte field costs 136, 127 and 0 variable bytes on the three
ledgers. For an empty resource the outgoing copy sets the peak in
all three. As the field varies, the results in [KRaw](Data/KRaw.csv) separate the
cost of the register from the cost of buffering the complete body.
Reproduce with `lake exe KRawStudy | cmp - Research/Data/KRaw.csv`.

The fixed register itself takes 64 bits and may displace other live
state. Include it on the fixed-storage axis of a per-workload decision.
A port may also have a separately allocated copy of a caller buffer.
The constant-time price comparison assumes the payload length, raw
field extent and header amounts are known and bounded.

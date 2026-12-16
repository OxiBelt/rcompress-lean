# When a payload reversal survives plain escape

## Which losses reach the wire?

The [earlier bit-price argument](ZstdExact.md) was stated
for a total block source. [ModelGap](../RCompress/Formats/Zstd/Joint/ModelGap.lean) specializes it to any
legal token stream by supplying that stream on the
chosen input and literal encoding elsewhere. For bit
price P and a payload that beats plain storage, P/8+4
with integer division is a lower bound on the payload.

If that expression is below the source length n, there
must be at least one copy. The all-literal price would
already be 8n. With an active stream, P ≥ 8L+17 where L
is the literal count. Thus L+7 ≤ n. Combining the exact
header lengths with P gives a sharper upper bound for
such a stream.

## Two different reversals

On [0,1,0,1,0] a copy after two literals costs 35 bits
against 40 for all literals. The payloads take eight and
seven bytes respectively, but raw storage takes five.
The proof checks both costs and the expansion. On seven
equal bytes, the bit winner takes seven payload bytes
versus three, but a plain run takes one.

[ZGapStudy](../ZGapStudy.lean) also checks every legal parse on twelve prefixes
of the [existing threshold witness](../RCompress/Experiments/HeaderThreshold.lean).
The 39-byte case has 71 legal parses, one bit minimizer
and an escaped size loss of one. Reproduce [ZGap](Data/ZGap.csv) with
`lake exe ZGapStudy | cmp - Research/Data/ZGap.csv`. The goal is to prove whether any shorter mixed
source can have this escaping loss.

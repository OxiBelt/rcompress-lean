# Peak budgets without byte replay

## Fold law

For each charged mode choose its open contribution D from the
[three local prices](ContainerRawPeak.md). On an empty sequence
return the initial pending volume L. On a nonempty sequence take
the maximum of L+D and the price of the remaining sequence from
the next layout state. Repeatedly charging an endpoint is harmless
under maximum. The law does not sum local peaks or add maxima for
buffers that need never coexist.

[PeakReplay](../RCompress/Formats/Container/PeakReplay.lean) defines `Costed` as a simulation contract. The packed and
buffered consumers satisfy it by the earlier chunk theorems.
`Costed.sequence` inducts over the independent wire grammar.
`Occupancy.embedding` transports peaks into the full drivers and
`signature` discharges the fixed opening bytes. The theorem
`realized` makes the link to the parsed frame and the original
handler. `all` applies it when packet extraction succeeds. In
particular, `budget` characterizes *all* cuts of the packed reader
by the same scalar quantity. Successful archive and layout
hypotheses matter. A malformed or unfinished prefix can still be
measured directly.

## Costs and experiment

There is one local contribution and one maximum per chunk after
its debt, payload size, role and field width are known. Recomputing
the volume, materializing content or revalidating the directory is
not included in this constant per-chunk arithmetic. A port should
track incoming volume and next obligations incrementally. Later
placement work may be able to avoid even those layout replays.

[KChainStudy](../KChainStudy.lean) tries four source families, both bit conventions and all
gaps. Of 500 gaps, 422 emit a frame and all of them extract. The
three predicted maxima equal the direct measurements. With length
fields held fixed, streaming improves 360 of the 422 results. Long
ordinary payloads account for many ties. The largest fixed-field
difference on these fixtures is two bytes. The largest additional
streaming gain is 293 bytes. These are absolute differences in
variable octets. Reproduce [KChain](Data/KChain.csv) with `lake exe KChainStudy | cmp - Research/Data/KChain.csv`.

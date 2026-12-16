# Three positive copy-count probes

## The first incoming copy is already known

For an [active prefix](ZstdPrefixShape.md), reduce the
positive copy count c to one plus the latest earlier
left threshold shift, starting with one. The proposed
replacement pays the same additional fee. The other fee
cannot increase. Thus the signed disadvantage can only
increase, and the relaxed source budget still admits the
original literal and pending counts.

[CountEvents](../RCompress/Formats/Zstd/Joint/CountEvents.lean) proves the transfer and the three-entry bound. The
opening threshold at one is always skipped. The two later
thresholds may each contribute one more point. Some
candidates at the horizon limit need a final feasibility
test because an active prefix requires a literal too.

## Controls

[ZRisesStudy](../ZRisesStudy.lean) checks 24 representative pairs per horizon, nine
horizons and every positive count allowing a literal.
Across 1,866,024 cases, 344 values cover all pairs and
counts. For 1,865,745 cases the first adequate event has
a strictly smaller count. At the maximum horizon the
sample size is 60 for 1,048,560 cases. Reproduce [ZRises](Data/ZRises.csv)
with `lake exe ZRisesStudy | cmp - Research/Data/ZRises.csv`. A future implementation can compute the two
threshold shifts directly and keep only positive legal
results.

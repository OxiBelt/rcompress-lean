# Account for the short zero counter

[DetailedCensus](../RCompress/Formats/Deflate/Coupled/DetailedCensus.lean) refines the cost ledger. Write D for directly transmitted
positive widths, R for previous-width repeats, L for long zero
runs and Z for the combined number of direct zeros and short
zero runs. Let J count only short runs. The earlier lower bill
charged Z at the cheaper active symbol price. It lost the extra
bits of 17. The refined charge adds 3J.

Outside long runs the number of slots is at most

    Q = D + 6R + Z + 9J.

This counts up to ten slots per short run. The equation is
deliberately generous when repeats are shorter. A cover records
the previous value, so a positive slot followed by a single
final zero needs J < Z. No assumption excludes runs across the
distance boundary.

[KCDetailStudy](../KCDetailStudy.lean) checks the local capacity and extra-bit charges in
[KCDetail](Data/KCDetail.csv) with previous values zero and four. A port can accumulate
these quantities in one pass using five counters. Reproduce with `lake exe KCDetailStudy | cmp - Research/Data/KCDetail.csv`.

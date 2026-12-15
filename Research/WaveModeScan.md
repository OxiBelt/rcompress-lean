# When the price scan pays for itself

## Correctness

[ModeScan](../RCompress/Algorithms/Waves/ModeScan.lean) checks nondecreasing fee order once using adjacent modes.
For any emitted reach vector from an admitted stream, a cheaper
mode with a longer reach pays no more after incorporating the
correct predecessor. The proof uses prefix monotonicity and the
[discount identity](WaveNormalizedPrices.md), so it applies
even after modular wrapping. Use the [strict reach scan](WaveModePruning.md)
only for acceptable orders. Otherwise preserve all proposals.

`equivalent` proves equality of the complete register fold on
any valid prefix of a supported menu. `price_eq` includes empty
input and unsupported menus. Equality is of price and retained
state. No claim is made about preserving which duplicate mode
would be selected by a full traceback implementation.

## Charged decision

Let P be the number of full lookups, Q the retained number,
C the price of each lookup plus extension and H the scan
overhead. Improvement requires (P−Q)C > H. The study bounds H
by one comparison per menu entry per byte on the ordered branch
plus at most M−1 setup comparisons for an M-entry menu.
Ignoring the short-circuit savings on an unsorted menu makes
this a conservative control. It excludes the cost of allocating
temporary lists.

| Pattern, 2,048 bytes at width 64 | P | Q | First winning integer C |
|---|---:|---:|---:|
| Literals | 14,336 | 2,048 | 2 |
| Distance one | 14,336 | 14,273 | 228 |
| Distance seven | 14,336 | 10,135 | 4 |
| Mixed | 14,336 | 8,102 | 3 |

[WScanStudy](../WScanStudy.lean) checks against both the unrestricted residue engine and
the full traceback table. Of 420 trials, 192 save a query and
148 win under the stated model at C = 3. The saved queries on
the unit chain come from startup. A fixed extra scan on that
workload has little value. Zero in the threshold column denotes
no strict gain at any positive per-lookup price. Reproduce
[WScan](Data/WScan.csv) with `lake exe WScanStudy | cmp - Research/Data/WScan.csv`. A future port should retain separate
strategies and consider fusing the maximum test with the
already required reach update.

# A byte-optimal dynamic encoder with at most three excess bits

[ByteOptimum](../RCompress/Formats/Deflate/Coupled/ByteOptimum.lean) dispatches in this order.

1. On the 24 shortest positions use the two-unit-leaf model.
2. From 249 on, use the eight-leaf model if still undecided.
3. In the remainder of the compact region use the six-header
   selector.
4. Else use the universal two-unit-leaf model.

For the three-bit bound, the first case already attains 92.
Other positions in the compact region need at least 93 and
cost at most 96. Outside it the lower bound is 97 and the
fallback never exceeds 100. For bytes all 80 positions in
the compact region attain 12. The other 176 attain 13.
No claim about shortest bits within an unresolved price
interval is required.

| Writer | Total block bits | Sum of rounded bytes |
|---|---:|---:|
| Training | 30,588 | 4,004 |
| Four gap programs | 25,344 | 3,300 |
| Coupled choice | 25,150 | 3,248 |

[KCPriceStudy](../KCPriceStudy.lean) retains each position in [KCPrice](Data/KCPrice.csv). These are separate
streams. Combining them before rounding would change the
objective. The universal quantifier includes all legal complete
dynamic headers and token streams for this source, with empty
history. A general encoder should still compare other block
types before paying the dynamic overhead. Reproduce with `lake exe KCPriceStudy | cmp - Research/Data/KCPrice.csv`.

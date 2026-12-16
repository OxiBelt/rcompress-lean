# Map physical headers to four budgets

[HeightBands](../RCompress/Formats/Deflate/Coupled/HeightBands.lean) lets h be the transmitted field count and sets
t = 10 − floor(h/2). The permutation in
[RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7)
forces every active width to be at least t. The body contributes
at least 2t. After the framing bits and metadata the command
price B satisfies

    17 + 3h + B + 2t ≤ 96.

The earlier complete-profile floors exclude h below 12.
For t = 1, 2, 3, 4 the necessary leaf counts are respectively
2, 4, 8, 16 and the relaxed ceilings for B are 23, 27, 31, 35.
Odd field counts can tighten the ceiling. The summary deliberately
uses the more permissive ceiling in each pair.

[KCCountStudy](../KCCountStudy.lean) retains the original h in [KCCount](Data/KCCount.csv). The sentinel 16
denotes absence of any positive width code. The possible column
only checks a lower price against a budget. Reproduce with `lake exe KCCountStudy | cmp - Research/Data/KCCount.csv`.

# Four configuration bands cover every ordinary address

[OrdinaryChoice](../RCompress/Formats/Brotli/Reference/OrdinaryChoice.lean) uses these (NPOSTFIX, NDIRECT) pairs in ascending distance order.

| Distance | Pair | Index |
|---|---|---|
| 1 to 16 | (0, 0) | Initial short symbol |
| 17 to 48 | (2, 48) | Direct |
| 49 to 536,870,992 | (3, 112) | Numeric inverse |
| 536,870,993 to 536,871,000 | (3, 120) | Numeric inverse |

The long band's endpoint at extra width w is 2^(w+5)+80. Its final value explains exactly when the larger direct range becomes indispensable. Comparisons select a configuration, with row computation still required for the inverse.

[LUSelectStudy](../LUSelectStudy.lean) records the checks in [LUSelect](Data/LUSelect.csv). Reproduce with `lake exe LUSelectStudy | cmp - Research/Data/LUSelect.csv`.

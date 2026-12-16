# Selecting the cheapest feasible fresh origin by extrema

[EarliestOrigin](../RCompress/Formats/Zstd/Huffman/Reduction/EarliestOrigin.lean) folds a lower bound from zero and verifies every literal is at least that bound. A fused scan can also accumulate the minimum and maximum. If there are no literals the earliest value is zero and all origins are feasible. Every feasible origin gives the same payload length for a fixed stream count, so the book price decides the best fresh installation.

This rule is local. An already installed compatible tree may cost nothing. A later block may also reward a different origin. Preserve the full feasible interval for lookahead scheduling.

[KOOriginStudy](../KOOriginStudy.lean) compares admission and the selected price against all 241 origins for every pair of extrema in [KOOrigin](Data/KOOrigin.csv). Reproduce with `lake exe KOOriginStudy | cmp - Research/Data/KOOrigin.csv`.

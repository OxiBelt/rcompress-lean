# A closed-form deterministic minimax decision

[MinimaxPath](../RCompress/Formats/Zstd/Templates/Schedule/Robust/MinimaxPath.lean) is the policy specification. First solve the reverse problem and get F for every exit. Select u with the largest F, set D=F(u), S=max F(t) for t≠u and P=H(u)−D.

| Condition | Reverse start for reconstruction | Immediate price | Worst extra bytes |
|---|---|---:|---:|
| P+S < D | u | V+P | P+S |
| Otherwise | absent | V | D |

The strict branch implies positive benefit. Its reconstructed path therefore ends at u. In the other branch any ordinary minimum has exposure at most D, and the lower bound rules out improvement. On equality use the cheaper immediate path. This is an optimization of worst excess bytes with a deterministic commitment. It says nothing about an expected distribution of futures.

[KROptStudy](../KROptStudy.lean) prices actual marks and exhausts the short test family in [KROpt](Data/KROpt.csv). Reproduce with `lake exe KROptStudy | cmp - Research/Data/KROpt.csv`.

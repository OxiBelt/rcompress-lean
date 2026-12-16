# Charging a terminal table without constraining the path

[ExitMinimum](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ExitMinimum.lean) defines T(s,J,t) by the minimum cost on J followed by the probe of t, less the fixed probe offset. The extractable path and competitor bounds prove this equals the minimum of n+D(e,t) over paths on J starting at s and ending at e.

Charging for the desired exit permits a different actual exit when the desired state would be too expensive. With an absent target the toll vanishes and T reduces to the ordinary optimum V(s,J). The proof guards subtraction by showing the probe offset is paid on every legal suffix.

[KRMinStudy](../KRMinStudy.lean) records the range and counts of zero and full surcharges in [KRMin](Data/KRMin.csv). Reproduce with `lake exe KRMinStudy | cmp - Research/Data/KRMin.csv`.

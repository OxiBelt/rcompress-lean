# Bound frame credit before decoding the first block

[FrameAllowance](../RCompress/Algorithms/Reservation/FrameAllowance.lean) starts with the independent output relation. When the header declares a size, every successful execution must emit exactly that many bytes. Intersecting credit with the declaration therefore preserves the success predicate for every candidate output. Option extensionality preserves failure too. An absent field leaves the allowance unchanged, including on streams whose header gives no useful hint about their eventual size.

Use one comparison and a minimum at frame entry. Keep the declared length check at exit. A reduced upper bound alone would admit a short payload. [NZCapStudy](../Experiments/NZCapStudy.lean) compares the answers for short, exact, absent and very large declarations in [NZCap](Data/NZCap.csv). Reproduce with `lake exe ScheduledFrameStudy NZCap | cmp - Research/Data/NZCap.csv`.

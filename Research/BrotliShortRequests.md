# A demand-driven order search with an exact request trace

[TraceRequests](../RCompress/Formats/Brotli/Snapshots/Order/TraceRequests.lean) represents a query by an objective and a continuation receiving the resulting order. Only the chosen continuation is run. The trace is assembled when that call returns. This makes the measured unit a query to the solver, including cases where two queries would return the same witness. The proof never substitutes distinct-output counts for calls.

The first result either terminates the plan or requests the body optimum. Once both are known, compare the price of the inferred point to the prices of the returned orders. Ties retain the earlier order and skip the extra call. When the last request is made, compare its real price with the current best.

[MPTraceStudy](../Experiments/MPTraceStudy.lean) includes a synthetic nine-label family. The diagnostic replay also requests all three solutions independently to check the comparison. [MPTrace](Data/MPTrace.csv) counts only the adaptive trace. Reproduce with `lake exe TailSearchStudy MPTrace | cmp - Research/Data/MPTrace.csv`.

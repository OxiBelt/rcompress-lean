# Exact reconstruction from touched initial positions

[KeyRestoration](../RCompress/Formats/Zlib/Preset/KeyRestoration.lean) uses [the fixed-parse projection](HistoryCredit.md). Positions are backward indices in the preset that directly influence the token stream. They are listed once in a deterministic order. The reconstruction creates the required extent, inserts those values and uses the same token interpreter. Invalid sources never become keys merely because zero-filled gaps could make a synthetic copy executable.

The key length counts distinct values by address. The reconstruction workspace can require a much longer surrogate, up to the entire window. The argument addresses the completed result of this trace. Continuing into an unknown future block can require additional history.

[NDRecoverStudy](../Experiments/NDRecoverStudy.lean) compares sparse reconstruction and replay on the original history and checks re-extraction in [NDRecover](Data/NDRecover.csv). Reproduce with `lake exe ProjectTraceStudy NDRecover | cmp - Research/Data/NDRecover.csv`.

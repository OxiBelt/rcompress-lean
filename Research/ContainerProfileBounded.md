# One bounded packet parse for four layout tests

[FourLayouts](../RCompress/Formats/Container/Profiles/FourLayouts.lean) constructs a sink that creates the monitor from the flags, updates once per completed chunk and evaluates at final size. It maps incomplete syntax or a cap violation to an empty profile set for this diagnostic. The theorem is explicit about both structure and admission. A separate application may need a richer distinction between a valid but over-budget file and malformed input.

[NKCheckStudy](../Experiments/NKCheckStudy.lean) exhausts every split of twelve fixtures and compares against the individual early layout checkers in [NKCheck](Data/NKCheck.csv). The output reports only structural acceptance and can still admit data that later fails checksum or continuation validation. Reproduce with `lake exe ProfileMonitorStudy NKCheck | cmp - Research/Data/NKCheck.csv`.

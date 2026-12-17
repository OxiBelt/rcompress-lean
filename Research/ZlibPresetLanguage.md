# Observable history at the DEFLATE window

[ExposedHistory](../RCompress/Formats/Zlib/Preset/ExposedHistory.lean) studies replacement before the body is available. For [RFC 1951 §3.2.5](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5), a distance can refer into a preset or earlier output. Define two histories as equivalent if for every raw word and every candidate result the independent DEFLATE stream relations agree. This differs from the [specific-token history test](HistoryCredit.md) on a known parse.

Read distance i+1 as position i of the reversed history. Both absent values count as equal. Taking a prefix of this reversed sequence is the reverse of retaining the corresponding suffix. The executable reader trims at its effective window before processing bits. This gives the forward substitution implication with no condition on tokenization, compressed block count or successful decoding.

[NAViewStudy](../Experiments/NAViewStudy.lean) checks all pairs of 127 histories for windows zero through eight. The small windows expose the combinatorics. The zlib-specific continuation uses the actual range 256 through 32,768. See [NAView](Data/NAView.csv). Reproduce with `lake exe PresetReachStudy NAView | cmp - Research/Data/NAView.csv`.

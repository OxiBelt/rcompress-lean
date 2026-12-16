# What a width command can buy

The research question is whether a cheapest payload followed by an
exact header optimizer can still lose an entire byte. Fix one final
dynamic block, empty history and the complete tree rule. Count
framing, transmitted metadata, all width commands, literal data and
end marker, then round up to bytes. Stored and fixed alternatives
are separate objectives.

[CommandLimits](../RCompress/Formats/Deflate/Coupled/CommandLimits.lean) starts at the declarative command productions of
[RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7).
The two zero runs cover at most 10 and 138 entries. Repeating a
previous positive width covers at most six. Reaching exactly one
entry forces direct coding. For an entire run list the minimum of
three and the decoded length bounds the number of bits from below.
These facts hold for arbitrary admissible code prices.

[KCStepStudy](../KCStepStudy.lean) decodes the generated commands before measuring them.
In [KCStep](Data/KCStep.csv), previous width 16 denotes the initial state without a
previous width. The experiments exercise four particular alphabets.
The proof quantifies over the command specification. Reproduce with `lake exe KCStepStudy | cmp - Research/Data/KCStep.csv`.

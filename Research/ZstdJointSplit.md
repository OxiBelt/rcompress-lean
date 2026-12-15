# Deferred literal pricing for Zstandard

## The backwards dependency

Under [RFC 8878 §3.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3),
a sequence includes a preceding literal count. A backwards
parser encounters the match while that count is still unknown.
Storing the entire pending match would distinguish suffixes
whose future bit costs are already equal.

The [predefined state quotient](ZstdQuotient.md) separates
the literal and match transitions. Use the match length now
to update its class. Charge the match and offset extra bits
and, on a nonfinal sequence, their two update widths.
Keep only the **successor** literal class, the **new** match
class, the open literal count and whether the sequence is
last. At a preceding match or block start, resolve the literal
count, its extra field and its update when applicable.
An all-literal suffix has no open sequence.

## Proof and scope

`delayed` in [FusedParseZstd](../RCompress/Formats/Zstd/Joint/FusedParseZstd.lean) reconstructs the full transition for every
suffix summary and pending count. `more` permits accumulating
another literal while leaving the charged component intact.
The proof concerns sizing and the state needed for future
charges. Actual serialization still needs physical symbols
and their values. The split uses the predefined tables.
Applying it to arbitrary FSE tables needs independent proofs
of their state dependence.

[ZDelayStudy](../ZDelayStudy.lean) exercises twelve pairs of classes and four tail
counts, including zero. It varies offset values, length
bands and literal fields through 131,071. All 276,480
comparisons agree with the unsplit charge. Some coordinates
are synthetic arithmetic probes. Reproduce [ZDelay](Data/ZDelay.csv) with `lake exe ZDelayStudy | cmp - Research/Data/ZDelay.csv`.

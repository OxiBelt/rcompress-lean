# Reprice every surviving parse and alias

## What a second pass is allowed to change

Keep every [efficient explicit parse](ZstdAfterSelection.md).
For each, allow a new schedule and enumerate every
forward assignment, with no terminal-history restriction.
A valid explicit assignment is always available. Every
candidate remains in the full joint grammar.

[RepricedSet](../RCompress/Formats/Zstd/Reverse/RepricedSet.lean) proves this specification equivalent at the
frontier to pairing each selected parse's minimum
schedule with its complete forward assignment list and
then pruning. The size measurement is tied to the
actual writer, and the timing coordinate is the issue
count, with no model of entropy decoder latency.

## A discrepancy after preserving all ties

[YSavedStudy](../YSavedStudy.lean) uses 16 pairs of zero and one runs plus a
15-byte three-symbol example. It checks four widths.
Across 7,732 parse instances the first stage keeps 243
witnesses producing 785 assignments. Reproduce [YSaved](Data/YSaved.csv)
with `lake exe YSavedStudy | cmp - Research/Data/YSaved.csv`.

At width eight on the last source three parsings survive
and offer six assignments. Their smallest payload is 14
bytes. Joint search finds 13. The two-run cases did not
distinguish these algorithms, even though several of
them distinguish early competition with plain blocks.
A proof of exclusion should cover the entire survivor
set before attributing the gap to the policy.

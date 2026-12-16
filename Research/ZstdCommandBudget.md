# Invert the sequence lower bound

## Exact inverse of a necessary condition

Fix a positive command count k and a count field of
a bytes. With section budget b the
[lower bound](ZstdCommandWitness.md) is affordable iff

    13k + 8(a+1) + 5 ≤ 8b.

Use natural subtraction with saturation at zero.
Divide 8b minus the constant by 13. Cap the result
at 127 for a = 1 and 32,511 for a = 2. Take the
maximum of these and the a = 3 result. A candidate
computed for an unnecessarily large field can only
underestimate what fits at smaller counts. [CommandBudget](../RCompress/Formats/Zstd/Reverse/CommandBudget.lean)
proves both directions, including budgets below the
cost of one positive command.

## Pruning rule

Subtract the actual stored literal cost and one byte
from source length. Any candidate strictly beating the
plain choice passes the capacity test for the resulting
budget. If later stages can only add commands, reject
a partial plan exceeding that cap once a valid lower
bound on total literal bytes is also known. Zero counts
still need their one-byte empty section.

[YQuotaStudy](../YQuotaStudy.lean) tests every integer budget through 131,072
by checking both sides of the inferred boundary. The
selected rows in [YQuota](Data/YQuota.csv) show the plateau at 32,511
commands through budget 52,836. Reproduce with `lake exe YQuotaStudy | cmp - Research/Data/YQuota.csv`.
The test characterizes the cost floor. Source length,
actual matches, the active alphabet and additional
charges can impose much smaller limits. Use widening
arithmetic or check the multiplication by eight.

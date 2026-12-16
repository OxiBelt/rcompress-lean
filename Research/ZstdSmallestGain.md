# Ten bytes is the first possible repeat frontier change

## A width-independent threshold

Combine [short parity](ZstdEarlyParity.md) with the
[finite witness](ZstdTenBytes.md). [SmallestGain](../RCompress/Formats/Zstd/Reverse/SmallestGain.lean) proves that for
each positive width w a source of length at most n
can introduce a new price iff n ≥ 10. The source used
for existence is independent of w. Full match depth,
the fixed header, dictionary-free initial state, stored
literal policy, predefined tables and direct execution
model are part of the statement.

Let I be the minimum issue count of the plain plan
and J the cost of the winning periodic program. The
explicit search returns exactly (19,I). With aliases
the result always includes (18,J) and includes (19,I)
precisely when I < J. The proof uses upper witnesses
and lower bounds for every permitted schedule.

At width three I = J = 4. At width four I = 3 and
J = 4. [YPointStudy](../YPointStudy.lean) checks widths one through 32, including
the change at a width larger than the input. Only one
and three have I = J in that sweep. Reproduce [YPoint](Data/YPoint.csv)
with `lake exe YPointStudy | cmp - Research/Data/YPoint.csv`.

## Consequence for a future encoder

The explicit payload ties the plain payload on this
source. Escaping on that tie before assigning offsets
can lose a byte. An implementation might keep every
compressed Pareto witness until after repricing. This
example does not by itself establish the limits of that
more conservative policy.

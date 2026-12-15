# An exponential frontier on copy streams

## Turn a subset-sum obstruction into a parse

At unit per-byte charge and unknown run fee 3 through 5, take a
copy of length 4q at distance 4 with its entire length covered
by the cap. It has q constant-distance callbacks. The fixed
and grouped paths contribute respective endpoint regrets
(q,0) and (0,q).

[SetupExplosion](../RCompress/Algorithms/Waves/SetupExplosion.lean) uses lengths 4 times powers of two in descending order.
A seed of four bytes suffices. `valid` builds a witness for the
overlapping copy relation and `model` proves the actual number
of runs in each job. For n positive the largest match and
required outer cap for this particular construction are 2·2ⁿ.
Use limits permitting the lengths. The token count grows
linearly but the expanded length also grows exponentially.

## Exact spectrum

Every assignment has the same sum of regrets, 2ⁿ−1. Selecting
which endpoint pays each power of two realizes every integer
in [0,2ⁿ−1] as the first coordinate. None can dominate another.
`pairs` and `exponential` prove the membership and exact size
of the [pruned DP](WaveSetupPareto.md). This is an output lower
bound for explicit lists indexed by token count. It does not
preclude compressed representations or a fast minimax choice.

`deflate_example` instantiates seven copies with lengths 256
down to 4, distance 4, four initial bytes and a 256-byte
address budget. It uses DEFLATE length and window limits at
the token interface. This witness alone does not serialize an
RFC stream, and arbitrary n requires a growing length policy.

## Checks and handoff

[WHardStudy](../WHardStudy.lean) tests zero through nine copies and replays the flags
on every returned plan. The nine-copy case has 512 efficient
rows at 2,044 expanded bytes. The seven-copy example has 128
at 508 bytes. Reproduce [WHard](Data/WHard.csv) with `lake exe WHardStudy | cmp - Research/Data/WHard.csv`. Never size a
generic exact Pareto table as a small constant per token.
When a compressed spectrum is available, expose a lookup
operation in addition to the enumerator.

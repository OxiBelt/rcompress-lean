# An implicit frontier for complete symmetric weights

## A closed spectrum

Assume endpoint penalties (q,0) and (0,q) as in the
[binary witness](WaveSetupExplosion.md), now allowing arbitrary
nonnegative weights. Process the list in its given order. Require
that each weight w is at most one plus the sum S of all later
weights. This suffices for complete coverage. The two translated
suffix intervals [0,S] and [w,w+S] have no integer gap.

[SetupBalance](../RCompress/Algorithms/Waves/SetupBalance.lean) constructs a flag list directly. For a target a between
zero and the total, select the first-coordinate charge w if it
fits. Continue with a−w. If it does not fit then a < w ≤ S+1,
so the suffix can supply the original target. The loss sum is
invariant. Hence the frontier contains every split and no other
pair. `spectrum` proves this against the actual endpoint solver.
Testing the weight condition only needs one reverse pass carrying
a suffix sum. The input order matters for that test. For historical context,
see J. L. Brown Jr.'s [Note on Complete Sequences of Integers](https://doi.org/10.2307/2311151)
and [Brown's criterion](https://archive.lib.msu.edu/crcmath/math/math/b/b416.htm).
Here the finite sufficiency argument is in reverse order,
allows zero weights and supplies a mask. The condition is not
necessary for the unordered subset sums of an arbitrary input.

## Selection and size

The minimax lower bound is half the sum rounded up. Request
the complementary half rounded down for the first coordinate.
`guarantee` covers every rate between 3 and 5 and `minimax_eq`
identifies the peak of the generic minimax answer. The compact
frontier needs a sum in addition to the weights. Each mask can
be reconstructed with a remaining target and one decision per
job. Retaining flags takes one logical bit per job. Arithmetic
cost depends on the bit length of the sum.

[WBalanceStudy](../WBalanceStudy.lean) uses four weight systems, enumerates every point through
nine jobs and samples larger systems through 256 jobs. The
1,477 small selections all matched explicit enumeration.
There are 224 additional sampled lookups, including binary
weights admitting 2²⁵⁶ points. Large cases use arithmetic
weights only. Reproduce [WBalance](Data/WBalance.csv) with `lake exe WBalanceStudy | cmp - Research/Data/WBalance.csv`.

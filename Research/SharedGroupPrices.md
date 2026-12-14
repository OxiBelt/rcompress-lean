# Concurrent and sequential dictionary clients

Minimize retained shared dictionary bytes and **one** aggregate
window measure for a collection of streams. Concurrent clients
are charged the sum of declared windows. Sequential clients
are charged their maximum. These model two resource policies.
They do not predict actual allocation, reuse or peak physical
memory. Charge the dictionary once. Keep the stream order fixed.
There is a separate decision variable for each occurrence.

## Reduction

[ClientPrices](../RCompress/Cost/ClientPrices.lean)
defines legal assignments independently of selection. The
Pareto specification quantifies over all such assignments
and all feasible common cuts. Choose the least declared
window per client at fixed c. This minimizes either
aggregate. A cut c is efficient exactly when all larger
feasible cuts strictly increase the aggregate price.

[GroupCurve](../RCompress/Cost/GroupCurve.lean)
proves monotonicity. A stream with no static word uses a
fixed window. A stream with a static word strictly increases
its minimum window between any two distinct feasible cuts.
Therefore the concurrent sum strictly increases if any
static client is present. For the sequential peak, if the
maximum is above its initial value, a static client must
be responsible. Its window strictly increases on the next
feasible cut, forcing the maximum to increase too. The
peak can have a plateau only at the beginning.

[InitialPeak](../RCompress/Cost/InitialPeak.lean) finds
the last cut on that plateau. Compute H, the maximum
declared window at zero cut. For each client with static
references and original window A impose `c ≤ max(0,H−A)`.
Take the minimum of these bounds and the original dictionary
size. Append one [probe](SharedGroupWidth.md) for that
threshold. The resulting maximum cut is the largest cut
whose peak is still H. This also handles empty collections
and pinned clients.

## Menu and cost

For the concurrent policy keep all feasible cuts if a static
word occurs. Otherwise return only the largest. For sequential
clients filter this list at or above the computed plateau end.
[GroupEfficient](../RCompress/Cost/GroupEfficient.lean)
and [GroupMenu](../RCompress/Algorithms/GroupMenu.lean)
prove both policies exactly. [GroupLimit](../RCompress/Cost/GroupLimit.lean)
proves sortedness, nonemptiness and the 53-entry bound.
In the static case distinct efficient cuts map injectively
to the distinct admissible window exponents of any one
static client. They can therefore be enumerated directly
from the compact constraint. Never enumerate every byte
cut in a production selector.

The prototype computes several linear passes over m client
reports. The probes and summaries admit constant-space
reduction apart from the input reports. Generating the
concurrent menu costs a linear pass plus work proportional
to its output length. The sequential strategy may additionally
scan up to 53 candidates. Computing a complete assignment
for each returned cut needs one row per client per cut.
Reusing memory by scheduling is an assumption of the peak
model and requires independent engineering validation.

## Independent assignments

`lake exe BGroupStudy` reproduces [320 ordered pairs](Data/BGroup.csv).
The oracle enumerates all byte cuts at five dictionary lengths
and explicitly combines the admissible targets of both clients
at exponents 10 through 13. Scan cuts from largest to smallest
and keep every strict improvement in each aggregate. No
minimum-window lemma is used by this reference computation.
Every result agreed. The CSV lists all 527 concurrent points
and marks the 473 that also survive sequential pricing.

The policies differ on 38 pairs. With 4,096 dictionary bytes
and clients `history` and `edge10`, all four cuts are efficient
for concurrent service. Total windows rise from 9,184 to
16,352 bytes. For sequential service the peak is always
8,176 bytes. Retaining zero dictionary bytes dominates the
other three choices. These are controlled address workloads,
with no timing or total-memory claims.

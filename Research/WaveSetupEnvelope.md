# One uncertain run price for an entire workload

## One common cost

Assume a known nonnegative per-byte charge and a single uncertain
nonnegative integer rate t per run, common across a workload.
A fixed assignment chooses either path independently for each
copy before t is known. Literals have identical cost and are
removed. Each job has a fixed charge or a variable charge
t times its number of runs. The [known-price optimum](WaveSetupChoice.md)
chooses the cheaper path on every occurrence.

Let C(x,t) be the cost for mask x and O(t) the known-price
minimum. The regret is C(x,t)−O(t). For any rate between L
and H, take an optimal rival y at that rate. If x has no more
variable callbacks than y, the difference C(x,t)−C(y,t) is
largest at L. Otherwise it is largest at H. Replacing y by
the endpoint optimum can only increase the gap. Both endpoints
are themselves allowed. [SetupEnvelope](../RCompress/Algorithms/Waves/SetupEnvelope.lean) proves this argument on natural
costs and also proves that the chosen flags preserve all byte
operations. It makes no independence assumption between occurrences.

## A mixed winner on identical copies

Consider two identical jobs with fixed cost 3 and one variable
callback each, with rates 1 through 5. Both uniform assignments
lose four units at one endpoint. One job on each path loses at
most two. `gap` checks the arithmetic. In particular, an identical
threshold on indistinguishable copies cannot express this mixture.
Two length-three copies at distance three realize the jobs.

## Evidence and scope

[WRobStudy](../WRobStudy.lean) compares all integral rates in each interval against
the endpoint theorem, charging the actual cached choices and
comparing with the known-price solver. Across 252 workload and
rate-window settings there are 7,308 assignment cases and
48,720 rate observations. A strategy calibrated to the floor
of the midpoint loses in 40 cases. The goal is to minimize
regret in each workload separately. Reproduce [WRob](Data/WRob.csv) with `lake exe WRobStudy | cmp - Research/Data/WRob.csv`.
If run prices can vary independently at each copy this common-rate
adversary is inappropriate. A mixed assignment can then lose on
both choices at once.

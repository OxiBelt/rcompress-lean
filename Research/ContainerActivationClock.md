# One monotone sweep across delayed events

To evaluate several related [fixed points](ContainerSizeSweep.md),
give every unit event a threshold and a release
query. At query i include exactly the events whose
release is at most i, solve the threshold problem,
and return its least price. This is the independent
reference. It can discard information about prior
queries and redo the same comparisons many times.

## Separating two orders

[ActivationClock](../RCompress/Formats/Container/ActivationClock.lean) sorts by threshold. When the current price
reaches the next threshold, remove that event and
add one to the payment function at every time from
its release onward. A future release contributes
nothing now. Keep removing reachable events until
the remaining stream is empty or its head is too
expensive. Retain both the updated function and
the rest of the stream for the next query.

With a monotone charge function, once the threshold
is reached it stays reachable at later times. This
permits retiring a threshold before its release.
It does **not** permit applying its cost before
release. The proof preserves the current answer
and future answers together. It also permits
multiple equal thresholds and release times that
are not sorted.

Each retirement shortens the stream. The functional
payment representation is intentionally simple.
Successive updates can make evaluation expensive.
A finite indexed calendar can avoid this chain
when the query count is known.

## Checks

[DTimeStudy](../DTimeStudy.lean) compares 279,620 small event streams with
fresh solves at five consecutive query positions.
All 1,398,100 answers agree. A negative control
instead charges every reached event immediately.
That changes 180,735 vectors. Preserve this case
when porting the sweep to avoid conflating known
future work with its current cost.

Replay [DTime](Data/DTime.csv) with `lake exe DTimeStudy | cmp - Research/Data/DTime.csv`.

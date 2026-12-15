# One ordered queue per opening fee

The [restart recurrence](ContainerRestartPlan.md)
contains a minimum over a sliding interval of up
to D prior decisions. For the two-tile-width
alphabet each candidate adds one of just two
fees. Its class depends on whether its first
block begins with a resource. This suggests
keeping two first-in first-out queues.

## Invariants

[TileQueues](../RCompress/Formats/Container/TileQueues.lean) inserts each new candidate at the end of
its class, removes expired starts and compares
the two heads. Within one class both position
and price are ordered. The latter follows because
the best prefix price cannot decrease. The surviving
starts are a subset of the previous candidates
and a new candidate adds a nonnegative fee to
the previous minimum. Hence an arriving price
cannot be below an older one of its class.

The proof keeps every active start for later
expiration. Discarding newer entries merely
because they are more expensive would be
incorrect after the old head expires. The combined
queues cover all legal last-run starts and every
entry carries a reconstructible optimal prefix.
Their total length is at most D. This excludes
the predecessor histories needed to return a plan.

## Selection versus maintenance

The selection requires at most one price comparison
after the updates. The abstract list implementation
still filters entire queues and appends to their
ends. It is a refinement intermediate. Faster
maintenance requires a different representation.

[TQueueStudy](../TQueueStudy.lean) compares 21,483 full and two-queue decisions
on binary leading-tile patterns through nine blocks,
seven depth caps and three extent caps. Prices
always agree. The selected start lists agree in
14,081 cases. At the **last** update of each
test, a full minimum scan charges 74,784 comparisons
in aggregate and comparing nonempty heads charges
15,456. The totals omit earlier updates, filtering
and reconstruction.

Replay [TQueue](Data/TQueue.csv) with `lake exe TQueueStudy | cmp - Research/Data/TQueue.csv`.

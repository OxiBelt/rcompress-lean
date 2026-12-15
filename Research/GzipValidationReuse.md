# A matching minimax reader by reusing two answers

The [last-question argument](GzipValidationWorst.md)
forces at least 765 additional byte probes somewhere
on the decision tree of every reader improving on
the specified 256-record chain. Can a strategy
achieve that bound uniformly? [ValidationReuse](../RCompress/Formats/Gzip/ValidationReuse.lean) constructs one.

## Keep a continuation of the ordinary reader

Ask the baseline's first two questions, the second
identifier and the low payload length. Keep their
answers. If they match the chain, test its 765
interior validation positions. On any disagreement
continue at the baseline's **third** question.
The backup already knows the first two answers.
On a full match the [template certificate](GzipValidationTemplate.md)
allows immediate acceptance.

A match on both early and later probes forces
validity. A mismatch runs the exact ordinary
continuation. Thus `correct` holds on every
string of the specified length, including malformed
ones. A partial speculative scan costs at most 765
questions before returning to the original path.
On valid inputs with r records the uniform upper
bound is 3r+765. Exact matches still take 767 probes
including the two early ones.

## Which optimum was proved?

For each l between 0 and 251, require a strict
improvement on the chain of size 65,284+l. Compare
correct readers by their maximum excess over the
ordinary validator across **all legal regions of
that size**. Theorem `minimax` makes an allowance
feasible exactly when it is at least 765.

The earlier bound of 764 considers alternatives
producing the same trace. The one-probe increase
is necessary when the reader may leave that trace.
This result depends on the specified gain target.
It does not establish that this is the best policy
for a workload with a different distribution or
that every conceivable saving costs 765 elsewhere.

## Replay and decision

[GReuseStudy](../GReuseStudy.lean) checks all 256 initial jumps at each length
and six further cases per length including invalid
ones. The 66,024 checks retain the one saved probe
on the target. The late mismatch now costs 768
probes against a baseline of three. The previous
implementation spent 770. Under uniform variation
of the high byte, the specialized path uses 196,352
probes per set of 256, compared with 98,688 baseline
probes. Do not make this an unconditional fast path.
Its purpose is the sharp tradeoff and a concrete
method for avoiding repeated reads on fallback.

Replay [GReuse](Data/GReuse.csv) with `lake exe GReuseStudy | cmp - Research/Data/GReuse.csv`.

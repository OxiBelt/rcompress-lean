# What a late mismatch costs on a valid region

The [764-probe theorem](GzipValidationTradeoff.md)
compares inputs that keep the same trace. Expand the
comparison to **all** legal inputs of that length,
while requiring a strict improvement on the specified
chain template. [ValidationWorst](../RCompress/Formats/Gzip/ValidationWorst.lean) proves an additional probe
is unavoidable somewhere in the decision tree.

## Choosing the change after seeing the strategy

Fix a deterministic reader correct on all strings
of the chosen length, including malformed regions.
On the template it must query all [767 essential
positions](GzipValidationTemplate.md) and skip the
first high byte to improve. Consider its last query
to a position beyond the first four bytes.

No earlier query can have visited that same position.
Removing a repeated question from the list would
otherwise still cover the required set in fewer than
767 reads. Change its answer using the single-byte
rejection witness. Also replace the first high
length byte with 255. These two changes preserve
every answer up to the last interior query. Hence
all 765 interior positions have been probed when
the altered answer is received.

The result with the large initial jump is a legal
single record. To distinguish it from the rejected
witness the reader must probe the high byte. Its
second identifier and low byte are required too,
by the reserved identifier rule and the low-byte
reserve bound for this near-maximal jump. The three
head positions and 765 interior positions are
disjoint. The baseline needs only three probes.

Thus `uniform_lower` requires a loss allowance of
at least 765. The quantification covers all query
orders and adaptive continuations under the specified
template gain. It leaves open a different gain
requirement or a different observation model.

## Reproduction and caution

[GWorstStudy](../GWorstStudy.lean) reorders the same sites in four ways at all
252 lengths. It locates the final interior question,
constructs the rejected and accepted alternatives
and measures the traces of the simple fallback.
The selected input loses 767 probes in forward
order, 766 with one deferred head position and
765 in the two head-last orders. The observations
on a single constructed input are lower bounds on
the worst cost of those implementations.

Replay [GWorst](Data/GWorst.csv) with `lake exe GWorstStudy | cmp - Research/Data/GWorst.csv`.

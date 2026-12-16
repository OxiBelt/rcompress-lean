# A joint ledger for physical Zstandard sections

## A physical objective before rounding

The [delayed sequence transducer](ZstdPendingBands.md) commits
variable bits. This variant replaces a fixed eight-bit literal
charge with the source-dependent [raw payload term](ZstdStoredLiterals.md).
The state adds a capped literal count and a capped sequence
count to the delayed state. At close, pay the deferred literal
length, the remaining literal section header and the section
overhead. All prices use one eighth of a byte as a unit.

[StoredTariff](../RCompress/Formats/Zstd/Joint/StoredTariff.lean) proves the two field bounds, transition invariant and
complete price equality. The full counts do not participate
in the continuation key. They can be recovered from the
retained token witness for serialization. Each transition
requires at most the delayed table work and constant counter
work. In the product state bound, 4,097 × 32,513 possible
count pairs are still a serious cost. This is a reference
for the [compact transitions](ZstdResidualTransition.md).

## Independent prices

[ZRecordStudy](../ZRecordStudy.lean) constructs sequence lists separately for known pools
and distance-one match runs. Their quotient tallies plus the
literal writer and opening charge agree with the transducer.
All 22 cases run a reverse fold of actual transitions. The
shorter cases also run the recursive reference machine.
At 32,513 matches the count field stays at 32,512 while
the committed sequence bits continue increasing.
Reproduce [ZRecord](Data/ZRecord.csv) with `lake exe ZRecordStudy | cmp - Research/Data/ZRecord.csv`.

There is no byte-alignment state. The next step must show
that flooring gives the physical price and that no efficient
byte result is lost by pruning in finer units first.

# Select the next scanner from the last result

The [entry scanner](ContainerDirectoryScanner.md)
expects a different header after each successful
comparison. The repeated reader must therefore
choose its next scanner using the previous result.

[RowSeries](../RCompress/Formats/Container/RowSeries.lean) defines a consumer with a boundary state
and an active scanner state. At a boundary, start
the selected scanner on the new byte. When it
accepts, return to a boundary with its result.
When a scanner fails, no later bytes can revive
that execution. Closing the series while inside a
partially matched row fails. Packet boundaries
themselves do not finalize the series.

## Independent specification

The model relates each successful scanner call
to a grammar word and a state transition. It
requires a positive grammar and a scanner initially
waiting for input. The first-word argument accounts
for the unconsumed suffix. Soundness recurses on
strictly shorter inputs. Completeness instead
follows the given grammar derivation. The packet
theorem identifies the final state with the
ordinary sequence parser followed by a fallible
left fold.

Instantiating the result on directory entries
requires no intermediate list of parsed rows.
A sequence of n input bytes has at most floor(n/2)
complete rows because every pointer and header
length takes at least one byte. This does not
permit accepting a directory early. Row boundaries
can still leave earlier observations unmatched,
and new promises must survive until actual chunks
arrive.

## Evidence

[QSeriesStudy](../QSeriesStudy.lean) checks ordinary series, altered pointer
bytes, incomplete varints and header fragments.
Of 336 streams, 109 finish at a compatible row
boundary and 95 also discharge all old rows.
All byte-wise deliveries and 6,950 additional
packet splits agree with the independent sequence
and fold reference. Replay [QSeries](Data/QSeries.csv) with `lake exe QSeriesStudy | cmp - Research/Data/QSeries.csv`.

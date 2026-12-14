# Realizing conflicting Shared Brotli clients on complete files

## Construction

The abstract [group intersection](SharedIntersection.md)
and [scheduling](SharedGroupPrices.md) examples have complete
file counterparts. Each batch uses a single serialized shared
dictionary with D zero bytes of LZ history, the two custom
words and identity transform of [the sharpness family](BrotliTradeSharp.md).
All inputs are ordinary-mode streams.

[GroupInstance](../RCompress/Experiments/GroupInstance.lean)
starts a client at exponent i and inserts S(i)+t raw bytes,
where S(i) = 2^i−16. It ends with a copy command at distance
S(i)+D+1 and copy length four. That is a static reference
to word index zero with slack t. [RealList](../RCompress/Experiments/RealList.lean)
composes the actual records and proves the planner and group
rewriter use precisely the resulting client observations.

## Witnesses and negative results

[RealConflict](../RCompress/Experiments/RealConflict.lean)
gives complete inputs with original exponents 10 and 11.

* D=2,048 and t=2,048. The two efficient cuts are 0 and
  2,048 in both models. At the endpoint the first client
  rounds to exponent 12 and the second reaches 12 exactly.
* D=3,072 and t=3,073. The individually removable amounts
  are 3,072 and 2,048. The only efficient common cut is
  zero. This rules out a scheme that commits the smaller
  of the two maxima without retaining other information.

[RealHistory](../RCompress/Experiments/RealHistory.lean)
constructs a different client at exponent 13. It fills
5,000 bytes, then requests an explicit local copy four
bytes long at distance 5,000. Its minimum declaration
is fixed at 13 whatever common suffix is retained.
Pair it with a static client at exponent 10 and D=t=4,096.
[RealSchedule](../RCompress/Experiments/RealSchedule.lean)
proves the following exact menus and different success
of a concrete rewrite request.

| Cut | Sum | Peak | Efficient in sum | Efficient in peak |
| ---: | ---: | ---: | --- | --- |
| 0 | 9,184 | 8,176 | Yes | No |
| 1,024 | 10,208 | 8,176 | Yes | No |
| 3,072 | 12,256 | 8,176 | Yes | No |
| 4,096 | 16,352 | 8,176 | Yes | Yes |

The cut of 1,024 is legal under both semantics. The sequential
frontier selector refuses it because it is dominated. This
distinction affects any future API exposing efficient choices.
Applications requesting arbitrary feasible assignments would
need a different policy entry point.

## Reproduction

`lake exe BGroupRealStudy` regenerates [seven rows](Data/BGroupReal.csv).
The harness compares both computed menus to the predicted
lists and reruns the byte decoders on every selected pair
of streams. The proof uses a real custom dictionary with
first word `abcd`. The [earlier companions](SharedGroupWriter.md)
use built-in `time` for an independent reference codec.
The integer charges are declarations in bytes. The model
does not measure decoder allocations or throughput.

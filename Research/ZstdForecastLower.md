# How many bytes must a normalization predictor inspect?

## Observation model

A payload is already framed as a compressed Zstandard
block at window 131,072. Length and type are known. No
other side information is available. Compare the default
count rule in the [indexed predictor](ZstdBlockBypass.md)
under two input domains.

- Physical framing alone admits an arbitrary payload up
  to the block limit. A malformed payload must still
  receive the same prediction as the defined transducer.
- The stronger promise is a successful literal cut. This
  certifies a valid literal header and a packed extent
  inside the block. No assumption on the entropy data
  or sequences is made.

Queries reveal one byte. A certificate requires every
permitted payload of equal length agreeing at the queried
positions to have the same answer. This condition applies
to deterministic adaptive queries whose decisions depend
only on the stated inputs. The [general definitions](../RCompress/Core/ByteObservation.lean)
and [sparse witness construction](../RCompress/Core/SparseWitness.lean)
let the checker evaluate a short slice without constructing
an entire long list in the kernel.

## The bounds

[ForecastCertificate](../RCompress/Cost/ForecastCertificate.lean)
gives a seven-position certificate for both exact saving
and the decision that any byte would change. These are the
five header sites and two sites at the derived count offset.
Sites outside the known length always give no observation
and can be omitted. [ForecastMinimum](../RCompress/Cost/ForecastMinimum.lean)
proves three lower bounds.

| Domain | Question | Necessary on some input |
|---|---|---:|
| Physical | Does anything change? | 7 |
| Literal cut certified | Does anything change? | 6 |
| Literal cut certified | Exact number of bytes saved | 7 |

For the decision, use 17,419 payload bytes starting with
0e 01 00 01 11 hex. This denotes a five-byte four-stream
header with regenerated size 16 and packed size 17,412.
Fill that region with zeros and append 80 01. The count
shortens by one. Each of the seven inspected positions can
individually change the answer. Changing byte one from one
to zero removes the valid literal cut by reducing the
regenerated size to zero. The six other selected changes
preserve the cut.

For the exact amount, use a similar five-byte header with
packed size twelve and 1,024 extra trailing zeros after
the sequence count. All seven competing alternatives
retain a cut. Some affect the number of saved bytes without
changing the yes-or-no answer. The [checked substitutions](../RCompress/Cost/ForecastQuestions.lean)
include a different high packed-size byte which remains
inside this longer allocation.

These are physical payloads. Neither the examples nor
the lower bounds assert semantic decodability. They do
not rule out shortcuts after full validation or a different
protocol that permits arbitrary predictions on invalid input.

## Reproduction

Run `lake exe ZMarkStudy`. For both payloads, replace
each of the seven probed bytes by every possible byte.
Compare the indexed saving with an actual patch and
count differences with and without the literal cut
condition. [All 3,584 comparisons](Data/ZMark.csv)
agreed. Exactly one change at byte one of the large
example affects the decision. It is excluded by the
stronger promise. Testing those alternatives is separate
from the general theorem about all observation schedules.

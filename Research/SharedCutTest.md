# Invert the suffix problem for one dictionary client

## Which cuts can this stream tolerate?

Fix one decoded source client. It has window exponent i, a
maximum permitted exponent L with 10 ≤ i ≤ L ≤ 62, a
[validated source budget](BrotliSourceBudget.md) and an LZ
dictionary of D bytes. Let S(j) = 2^j−16. Instead of choosing
a window first, ask whether removing **c leading dictionary
bytes** is feasible for some declaration. This orientation
is useful when streams reference the same dictionary.

- Cutting zero bytes works with the least valid exponent
  reaching the ordinary history floor.
- No static references means the LZ floor J is sufficient.
  Every cut through D−J works at that same exponent.
- With static references, any positive cut requires the
  exchange conditions in the [single-client frontier](BrotliTrade.md).
  In particular, a pinned window or a zero static slack
  disallows every positive cut.
- In the remaining case let T be the least static slack and
  A = S(i). Bound c by `min(T,D−J,S(L)−A)`. The least
  feasible exponent is the one rounding A+c upwards.
  If that rounding is exact, the cut works. If it is not
  exact, the cut must equal T and all static slacks must
  coincide. Those are the precise plateau conditions.

[ClientGap](../RCompress/Cost/ClientGap.lean) proves equality
between exact rounding and the [power gap](SharedGaps.md)
predicate. [ClientChoice](../RCompress/Cost/ClientChoice.lean)
proves necessity, sufficiency and the least target exponent
for every admitted cut. [CutTest](../RCompress/Cost/CutTest.lean)
implements a bounded test with one constraint on positive
cuts strictly below the cap and one at the cap. Zero is
handled separately. A caller can answer a query by one
selection and one gap test after setup.

[ClientSource](../RCompress/Formats/Brotli/ClientSource.lean)
connects this criterion to raw typed address equality.
A client using any static reference strictly increases
its minimum chosen exponent as the feasible cut increases.
That strictness is important to the aggregate cost proof.
It does not hold for clients using only history and LZ
sources. Admission alone says nothing about the final
compressed length.

## Exhaustive suffix and exponent oracle

Run `lake exe BClientStudy` for [the per-grid data](Data/BClients.csv).
Use four old exponents, two policy caps and eight dictionary
lengths. For each configuration there are 26 traces,
including empty, history, shared, pinned, static and
multi-position cases. Enumerate c from zero through D+1,
so every grid includes an out-of-range request. For each
in-range c the oracle tries exponents in increasing order
and checks every address directly.

All 2,562,560 decisions and minimum-exponent answers
agreed. Of 149,874 admitted queries, 147,640 were positive
and strictly below the cap. In 374 cases, applying the
interior test at the cap would have incorrectly rejected
the only valid rounding opportunity. These are address
fixtures for the inverse search, without any assumption
that every abstract trace occurs in a file.

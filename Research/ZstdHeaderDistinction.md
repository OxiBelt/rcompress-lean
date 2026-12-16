# Why a fee band cannot replace its counter

## A future can reveal the count

For a terminal fee F constant from C onwards and strictly
below F(C) earlier, compare the functions a+F(x+p) and
b+F(y+p) of an incoming count p. Set p=C to force a=b
if they agree. For x<y and x<C choose p=C−1−x. Only y
reaches the final plateau. Conversely equal capped counts
stay equal when both advance.

[HeaderDistinction](../RCompress/Formats/Zstd/Joint/HeaderDistinction.lean) proves this characterization, sufficiency of the
finite tests through C and a state lower bound. A machine
which splits the charge into an amount paid at n and a
residual depending on a state and p must have distinct
states for 0 through C. The theorem requires every such
future. It is a bound for an isolated exact additive fee,
before byte rounding. It says nothing yet about the number
of feasible joint states in a particular block.

## The three staircases

The [literal fees](ZstdStoredLiterals.md) end their rises
at 4,096. The sequence count fee for predefined codes ends
at 32,512. Zero sequences use one byte. For a positive count,
include the count header, mode byte, 17 initial state bits
and one byte to implement the reverse stream's floor plus
stop-byte rule. See [RFC 8878 §3.1.1.3.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2)
and the independent [wire sizing proof](../RCompress/Formats/Zstd/Sizing.lean).

[ZDistStudy](../ZDistStudy.lean) checks every adjacent pair below the thresholds and
513 saturated counts per fee. Of 32,512 sequence neighbors
32,509 have the same current charge. Merging them permanently
by current charge would lose necessary distinctions.
Reproduce [ZDist](Data/ZDist.csv) with `lake exe ZDistStudy | cmp - Research/Data/ZDist.csv`.

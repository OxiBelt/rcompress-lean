# Tight archive savings at every body cap from eight

## Extremal result

Fix the effective body cap B with 8 ≤ B ≤ 2^63−1. Use the
[exact-extent archive](ContainerWitnessArchive.md), writing
m = 1 + floor(max(0,B−11)/22) empty resources. The three exact
maxima over packet boundaries are

    streamed                     4m
    buffered with fixed field    4m + B−1
    original buffered            4m + B−1 + 9

The [upper bounds](ContainerPeakOrder.md) become simultaneous
equalities. This shows the greatest *difference* over admitted
archives at this cap. It need not maximize either absolute peak.
An implementation that additionally limits total compressed bytes
or object count may exclude this witness.

## Argument

[MaximumSavings](../RCompress/Formats/Container/MaximumSavings.lean) proves that after each empty resource the header volume
increases by four. The ordinary interrupted cost adds only two
variable bytes before that jump. At directory arrival all 4m
header bytes are pending. The advertised copies exactly discharge
them. No promised header remains and the subsequent footer cannot
exceed the earlier peak. This identifies the streamed maximum
and a critical visit. Buffering the entire interrupted directory
instead holds 4m preceding header bytes, B−1 partial payload bytes
and, if charged, all nine original field bytes. The common bound
forces the maxima even if other chunks are included.
`actual` proves these are measurements of executable packet
readers, not just costs of abstract chunks.

## Reproduction and limits

[KSharpStudy](../KSharpStudy.lean) measures the whole archive, the state before the directory,
and the span ending just before the last directory byte. It checks
258 sizes with zero decoded credit. With B = 4,096, m = 186 the
reported peaks are 744, 4,839 and 4,848. Reproduce [KSharp](Data/KSharp.csv) with `lake exe KSharpStudy | cmp - Research/Data/KSharp.csv`.

These are pressure tests for variable storage. A port must still
account for field registers, resource and queue records, decoded
output budgets and memory temporarily held within each operation.
The proof does not assert proportional runtime savings, average
case improvement, or that this artificial spelling is a desirable
compression choice.

# Recover the mixed index from the live window

The [joint numbering](ContainerTileAggregate.md)
adds the total size of all earlier rank intervals to
the index within an extent. Computing that prefix
sum separately could erase the benefit of a compact
checkpoint. [TileMixed](../RCompress/Formats/Container/TileMixed.lean) reuses all four live count lanes.

## No extra pass

For n ≥ 3 write (a,b,c,d) for the counts ending at
A(n). Three applications of the recurrence give
A(n+3) = d + 2(a+b+c). The count is odd. The
offset O(n) = (A(n+3)−1)/2 is therefore

    a + b + c + floor(d/2).

For the initial extents below three the offset is
simply n. Widen the three terms to 65 bits, shift
the current count right by one and add the local rank.
`position` proves the bit-vector expression. The
range proof in `exact_finish` lifts the result to
the exact natural index. The intermediate future
count, which can exceed 65 bits, is never needed.

The byte path uses the [scanner](ContainerTileScanner.md)
and guards the total length at 112. Its saved return
value omits the extent. For a fixed convention
`roundtrip` and `canonical` give both directions.
`exact_limit` characterizes unused codes from
36,451,839,895,095,363,876 onward. The restoring
implementation still uses the linear extent search.
Do not read the fixed-size finalization cost as a
bound on this inverse.

## Evidence and handoff

[TMixedStudy](../TMixedStudy.lean) checks 892 rank probes. All starting and
last indices are included. A further 312 boundary
tests cover the last valid index per extent, the
following value and the maximal register value.
Of the sample, 878 indices fit 64 bits. Some individual
histories of length 102 also fit, but covering their
entire rank interval requires the extra bit. Preserve
the high bit separately if a packed batch uses
one 64-bit low word per item.

Replay [TMixed](Data/TMixed.csv) with `lake exe TMixedStudy | cmp - Research/Data/TMixed.csv`.

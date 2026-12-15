# A sharp first increment for zero-run header prices

Let w count zero positions and z maximal zero runs.
If z is positive the runs need at least z−1 intervening
positive positions. With N combined widths this gives
w+z ≤ N+1. [GapArea](../RCompress/Cost/GapArea.lean)
proves it by charging one initial credit if the first
width is zero. A positive value following the run
absorbs a separator cost even across the boundary
between the two transmitted data alphabets.

At most 318 combined widths are available.
The [price inequalities](DeflatePriceSlopes.md)
imply 12t ≤ 319 and hence t ≤ 26.
[AllowedSlope](../RCompress/Cost/AllowedSlope.lean)
proves the simultaneous bounds

```text
0 ≤ t ≤ 26
8t ≤ F(1) ≤ 2226−69t
F(0) ≤ 2226 when available.
```

## A legal example with t = 26

[SharpColumn](../RCompress/Experiments/SharpColumn.lean)
forms a full literal alphabet with four depths of four
and 24 depths of five. The distance alphabet has widths
1, 2, 2 on three positions. The remaining slots transmit
zero widths. There are five initial positive widths and
26 groups of eleven zeros followed by a positive width.
The last group in the literal alphabet ends at 280.
The next group crosses the 285 and 32 count boundary,
with four zeros on the left and seven on the right.
Index 256 is a live depth-five end marker.

Disable all three short symbols 0, 16 and 17. Give 18
either one bit or two in two feasible complete metadata
trees. Each run must use exactly one long command.
At these two prices the aggregate zero part costs
208 and 234 bits. Their difference is 26. This
measures the zero group alone. The rest of the
metadata can have a different price.

## Storing differences

[CurveVector](../RCompress/Algorithms/CurveVector.lean)
encodes the disabled result and an optional enabled
record. The latter holds F(1), t and five further
nonincreasing increments bounded above by t. Recover
F(i) by adding the first i−1 increments. Any valid
query agrees exactly with the original optional
response. Absence at price zero is independent of
whether long commands make the enabled cases possible.

`lake exe DZAreaStudy` writes and reads both actual
headers from the sharp example. It checks the price
summary on all 512 tariffs for that example, another
verified book and eleven artificial gap arrangements.
[The table](Data/DZArea.csv) includes eight triples
on the sharp input for which only a positive long
price works. The artificial arrangements supply run
length tests only. They need not be data books.

With known bounds the values already fit two 12-bit
prices and six five-bit increments, using a reserved
price for failure. A denser enumeration can exploit
the weak ordering and the two-sided restriction on
F(1). Its extra arithmetic must be charged separately.

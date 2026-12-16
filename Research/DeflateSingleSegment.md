# One positive seed forces one contiguous segment

[SingleSegment](../RCompress/Formats/Deflate/Coupled/SingleSegment.lean) works with the complete combined vector, including the
distance tree. Before a positive seed the only possible output
is zero. After the seed a previous-value repeat can preserve
the same positive width. Once a zero arrives the segment cannot
resume without a second seed.

This also proves that any two positive slots force all intervening
slots to be positive, and every positive literal width is the same.
The implication is one-way. Uniform widths could have been emitted
by multiple direct commands.

[KCShapeStudy](../KCShapeStudy.lean) inserts a width-four seed at each position among four
other commands chosen from seven direct and repeat patterns.
It excludes an initial previous-value repeat. [KCShape](Data/KCShape.csv) shows why
the grammar alone cannot reduce the 25-slot bound to 16. Reproduce with `lake exe KCShapeStudy | cmp - Research/Data/KCShape.csv`.

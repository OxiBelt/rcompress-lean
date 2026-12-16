# Price active DEFLATE distances by transmitted bits

## Replace the fixed-width ranking

A learned distance tree can assign shorter words to
more distant matches. The transmitted cost for active
symbol j is the book width plus max(floor(j/2)−1,0)
extra bits. [DistanceCharge](../RCompress/Formats/Deflate/Learned/DistanceCharge.lean) verifies this formula across the
distance bands in [RFC 1951 §3.2.5](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5)
and connects it to both existing implementations of
the price. A zero book width means the symbol is
unavailable. It must never be treated as a free word.

The symbol cap is 30 and every positive book width
is at most 15. The largest extra field is 13.
This yields a first bound of 28 values for the cost.
It ignores dependencies between widths imposed by
prefix coding.

[JChargeStudy](../JChargeStudy.lean) exhausts distances from one to 32,768 using
the dense reference book and checks both encoders.
Reproduce [JCharge](Data/JCharge.csv) with `lake exe JChargeStudy | cmp - Research/Data/JCharge.csv`. Complete price tables
for other books can be regenerated when their weights
change. The theorem works for any fitting book,
regardless of the training policy.

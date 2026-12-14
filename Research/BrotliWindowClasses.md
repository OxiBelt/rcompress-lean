# Exact state for every same-mode window query

## Information model

The consumer knows the original exponent a, the ordinary or
large-window flag and the proposed target exponent. It receives
a single label summarizing a list of resolved sites. Its only
obligation is to decide whether the target preserves all
[addresses](BrotliAddresses.md). It has no other information
about that trace. Let U be 24 in ordinary mode and 62 in large
mode under [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6).

If the original window covers the trace maximum, each answer
set is an upper interval of legal exponents. Its first member
can be any value from 10 through a. Otherwise the answer set
contains only a. At a=U this last set already occurs as the
upper interval starting at U. Keep the following levels.

```text
last = min(U,a+1)
classes = last−9
label(N) = min(last,max(10,1+floor(log₂(N+15))))−10
```

For query b, if 10+label exceeds a, accept exactly b=a.
Otherwise accept b≥10+label. The lowest feasible exponent is
`min(a,10+label)`. [WindowClass](../RCompress/Formats/Brotli/WindowClass.lean)
establishes these answers. The worst cases need 15 classes
(four bits) and 53 classes (six bits), respectively.

## Necessity and streaming

[AddressClasses](../RCompress/Cost/AddressClasses.lean)
constructs every label by one site. A non-pinned label can use
a local match at distance and position equal to the corresponding
window. Use one byte beyond the original window to realize
the additional pinned state. For distinct minimum exponents
probe the smaller. To separate the pinned state from the
last interval, probe the next larger legal exponent.
Inject these witnesses into the possible labels of any correct
classifier. The resulting lower bound is exact for each fixed a.
[LiveClass](../RCompress/Cost/LiveClass.lean) gives admissible
copy actions for all witnesses in the presence of a one-byte
shared prefix. This is a lower bound on the site observer,
without assuming a serialized encoding for every individual
input history.

[AddressFold](../RCompress/Algorithms/AddressFold.lean)
proves that the labels of separate portions combine by maximum.
A summary can stop updating precisely when the top class is
reached. A lower class can still be raised by appending the
top witness. **Only the summary work may stop.** The rest of
the source must still be validated and any required output
produced. Positions are absolute and the original exponent
is fixed across portions.

For a sequential implementation where position and distance
are available, one can instead keep the largest numerical
minimum and take a logarithm once. Repeated logarithms may
outweigh the small state saving. With a known saturated label
stop the comparisons as well. An alternative threshold test
can compare against the least position-distance minimum that
enters the top class. The implementation here uses one label
conversion per visited site and stores one running class,
excluding the pre-existing input. The four- and six-bit
figures describe the number of values. Lean represents the
state as a natural.

## Checks

Run `lake exe BClassStudy` for the
[68 per-window results](Data/BClasses.csv).
Enumerating the direct address answers to each legal target
gave 134 distinct classes summed over ordinary source windows
and 1,483 over extended ones. All 1,464 and 53,847 pairwise
merges, respectively, gave the maximum and passed the
continuation stop test. The ordinary 23- and 24-bit rows
share the maximum count of 15. The large 61- and 62-bit
rows similarly share the maximum of 53. This is exactly the
terminal-state collision predicted above.

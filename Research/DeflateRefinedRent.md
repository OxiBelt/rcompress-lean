# Optimize the four relaxed prices exactly

[RefinedRent](../RCompress/Formats/Deflate/Coupled/RefinedRent.lean) defines a premium over one bit per command symbol. If no
leaf has depth one, each occurrence costs at least one extra bit.
Otherwise only half the Kraft space remains. Among the other
three leaves, at most one can have depth two. Charge each of
the remaining occurrences one extra bit and charge two of the
three frequencies one further bit. Minimize over the shallow
leaf and over this pair.

The proof constructs all 13 candidate assignments, one balanced
and twelve permutations of the asymmetric tree. This makes
`tax` exact for the four active abstract prices. A real header
might require two distinct zero symbols or multiple positive
widths. Identifying their prices only yields a lower bound there.
The theorem does not choose a feasible HCLEN for each assignment.

For a fixed four-category histogram the comparison uses constant
space and work. [KCRentStudy](../KCRentStudy.lean) instead enumerates all four widths in
1 through 7 with Kraft sum at most one. [KCRent](Data/KCRent.csv) reports old and
sharp premiums and the number of minimizers. Reproduce with `lake exe KCRentStudy | cmp - Research/Data/KCRent.csv`.

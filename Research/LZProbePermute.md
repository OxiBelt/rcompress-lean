# Enumerate exactly the allowed fee orders

Select the head from the remaining list, erase that occurrence
and prepend it to each recursive result. The fuel is the exact
remaining length. The zero case therefore receives an empty
remainder.

[ProbePermute](../RCompress/Algorithms/Waves/ProbePermute.lean) uses the permutation between the original list and the
list exposing a chosen head. One direction constructs an
arbitrary generated permutation from its tail. The reverse
direction removes the head of an arbitrary target permutation
and invokes induction. This is a membership argument, independent
of the enumeration order.

[JOrdersStudy](../JOrdersStudy.lean) encodes each order as a fixed-length numeral in base n+1
and checks cardinality with a set. Reproduce [JOrders](Data/JOrders.csv) with `lake exe JOrdersStudy | cmp - Research/Data/JOrders.csv`.
The length is fixed within each case, so leading zero digits cause
no collision. A representation that mixed dimensions would need an
additional length field.

# Run conditional edge selection in a suffix ring

[GuardedRing](../RCompress/Algorithms/Waves/GuardedRing.lean) computes from eligible edges directly. Its state is a
recent-row ring with the same slots as the existing bounded solver.
Induction on the number of rows shows equality to the
[restored selector](LZGuardedSelector.md). The reference full
selector only drops unfitting and disabled edges, both of which
contribute no proposals. In that case equality holds at arbitrary
ring size, while frontier correctness additionally uses sufficient
slots and positive width.

For a work request the existing span argument supplies enough slots,
capped by the source length. The bound concerns positions. It says
nothing about the number of labels within a slot or about the
explicit token histories in the Lean prototype.

[JFastGateStudy](../JFastGateStudy.lean) checks three books and four widths with changing depth,
allowance and graph size. A restricted search and full gated search
agree as lists. Match substitution retains 1,255 efficient prices
in total but changes 231 ordered lists. Reproduce [JFastGate](Data/JFastGate.csv) with
`lake exe JFastGateStudy | cmp - Research/Data/JFastGate.csv`. For reproducible byte streams use the first variant or
specify and verify a secondary tie policy.

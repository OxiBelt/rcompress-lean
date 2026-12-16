# Characterize what a suffix gate must observe

Consider n edges of equal physical length. They consult a common
suffix. Let S be its occupancy bit, and Eᵢ the eligibility of edge i.
The required output is the vector S ∧ Eᵢ, retaining edge identity.
`none` names S and `some i` names Eᵢ. A certificate is a set of
answers that forces the same vector on every consistent completion.

[ProbeCertificates](../RCompress/Algorithms/Waves/ProbeCertificates.lean) proves necessity by changing an unseen edge and, when needed,
forcing the unobserved suffix on. If the suffix is hidden, flipping
it must leave all edge answers false. The converse follows by
checking the determined vector. Empty groups and repeated observations
are allowed.

[JExistStudy](../JExistStudy.lean) enumerates all assignments, all visibility masks and all
compatible alternative assignments through six edges. Reproduce
[JExist](Data/JExist.csv) with `lake exe JExistStudy | cmp - Research/Data/JExist.csv`. The model allows arbitrary combinations even if
some fields in a fixed codec are correlated. Deduplicate shared
predicates or account for their dependencies before interpreting
this as a lower bound on physical operations.

# Derive causal query paths from decision trees

[ProbeTranscript](../RCompress/Algorithms/Waves/ProbeTranscript.lean) defines a finite tree whose internal nodes ask one key and
whose leaves contain an output vector. Each branch may ask a
different next key. Structural recursion computes both the vector
and the path. Thus there is no oracle access at a leaf.

Induction shows that matching all answers on a path produces the
same path and output. A second induction on the prefix justifies
the next question even if its answer changes. A list collector
provides an executable way to build trees from fixed orders.

[JChoiceStudy](../JChoiceStudy.lean) enumerates input pairs to check path stability and compares
the output with the captured assignment. Reproduce [JChoice](Data/JChoice.csv) with
`lake exe JChoiceStudy | cmp - Research/Data/JChoice.csv`. The argument concerns deterministic, terminating queries.
Randomized error or probabilistic correctness falls outside it.
A future implementation can compile the chosen strategy as a loop
instead of constructing an explicit branching tree.

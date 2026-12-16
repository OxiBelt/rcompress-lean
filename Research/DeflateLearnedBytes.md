# Recover the physical byte frontier after rounding

Apply the monotone map (s,j) ↦ (⌈s/8⌉,j) to bit lengths and
issue counts. A bit-dominated candidate cannot become strictly
better after this transformation. Two incomparable bit prices,
however, can acquire the same first coordinate. Carry witnesses
through the map and prune the result again.

[LearnedBytes](../RCompress/Formats/Deflate/Learned/LearnedBytes.lean) derives actual stored size from the spelling proof. It
defines the byte objective by existence of a real wire string of
the claimed length, independently of this projection. Every
physical byte price has a covering retained spelling and every
retained spelling has a feasible schedule.

[JByteFrontStudy](../JByteFrontStudy.lean) computes reference prices by rounding all scheduled
pairs before comparison and materializes optimized outputs to
check lengths. Four cases lose a point. Reproduce [JByteFront](Data/JByteFront.csv) with
`lake exe JByteFrontStudy | cmp - Research/Data/JByteFront.csv`. This rounding belongs at the end of a byte-aligned stream.
Rounding each nonfinal block separately would charge nonexistent
padding.

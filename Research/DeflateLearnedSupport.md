# Recover the supported joint frontier

The first cost coordinate in the joint solver is the unpadded block
length. The second is the abstract issue count of an optimal direct
schedule at the requested lane width and effective history cap.
A late support filter is sound only if an unsupported route cannot
eliminate a supported point before filtering.

By the [strict separation](DeflateLearnedTariff.md), every price
dominating a supported point lies below the same cutoff. The general
coverage theorem supplies such a retained witness. The filter keeps
it. [LearnedSupport](../RCompress/Formats/Deflate/Learned/LearnedSupport.lean) also proves soundness of every retained witness and preserves
pairwise incomparability. Positive width is required for the scheduling
interpretation. With shallow search, coverage refers to the candidate
graph. The extra depth hypothesis in `full` discharges this restriction.

[JSupportStudy](../JSupportStudy.lean) enumerates the parses independently of the graph. It checks
symbol occupancy, emits the block and calculates the period cost before
taking the quadratic oracle frontier. Five books, three widths and all
eight-byte binary strings give 5,423 preliminary entries of which 3,327
are rejected. Compare [JSupport](Data/JSupport.csv) with `lake exe JSupportStudy | cmp - Research/Data/JSupport.csv`.

Keep the empty result distinct from encoding an empty source. The
former signals that an alternate model, block type or search domain is
needed. Retain this solver as a differential reference for earlier
filtering strategies. It can spend work extending infeasible paths.

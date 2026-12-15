# Composing pressure through an inserted directory

## Cost of a split

Use the [three-scalar summary](ContainerPeakSummary.md) for each
side. With summaries X and Y for the left and right portions,
let D and T be the interrupted charges of the directory and the
footer. The actual folded price is

    max(X.past, X.mass+D, Y.future, T).

[PeakComposition](../RCompress/Formats/Container/PeakComposition.lean) proves that the left portion accumulates its headers in reverse
order and adds the initial backlog to the local peak. The right portion
consumes promised headers in their listed order. Any promised headers
for a further portion stay live throughout this one. At the directory,
the reconciliation proof switches exactly between those representations.
The footer leaves no new entry. Layout control state plays no part in
these arithmetic updates after successful placement.

`Joint.exact` specializes the argument to a structurally selected
file. Moving the suffix changes its pointers but leaves its header
and payload prices unchanged. Use its unrelocated summary. The
changed directory span and footer address still need to be priced.
The theorem does not turn a structural placement into a resource
execution certificate. For a file accepted by extraction the
[whole-frame proof](ContainerPeakReplay.md) identifies the formula
with the actual variable peak at all packet cuts.

## Experiment and handoff

[MPairStudy](../MPairStudy.lean) computes the composition separately at every eligible gap.
It also parses and extracts the candidate and compares all three
reader charges with byte-level walks. Of 272 gaps, 230 placements
are admitted. Across 331,782 byte cuts, the header-only peak agrees
with the streamed peak on 19 placements. Streaming strictly reduces
the fixed-field control peak at 184. These proportions depend on
the chosen mixtures of ordinary lengths, padding and metadata.
Reproduce [MPair](Data/MPair.csv) with `lake exe MPairStudy | cmp - Research/Data/MPair.csv`.

Given summaries, computing the peak uses one addition and three
maxima. Prefix and suffix tables can share the source and avoid
per-candidate walks. Account separately for computing a legal
directory span, testing placement feasibility, and verifying that
any position-sensitive references are still valid.

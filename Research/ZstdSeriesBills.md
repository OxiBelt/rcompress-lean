# Why optional-size Zstandard series need at most two bills

## Objective and preconditions

For each independent standard frame use a [request](ZstdHeaderMenu.md)
and its own allowed forms. Sum header byte lengths including magic
and minimize the maximum declared window. Unchanged bodies, trailers
and skippable frames add a constant length. The peak objective assumes
serial processing and a reusable reservation. It does not bound a
decoder that holds multiple outputs or dictionaries concurrently.

[HeaderSchedule](../RCompress/Formats/Zstd/HeaderSchedule.lean)
proves that all efficient bills over arbitrary valid field widths
are preserved by the at-most-two choices per frame. This includes
the encoder rule that the unused bit must be clear.

## The common step

Suppose **each** frame either permits omission of the size or
forbids a single segment. In particular, this includes a wholly
optional collection, and one limited to grid headers.

Let `g(w)` be the smallest descriptor-grid window at least w,
using the extended [grid formula](ZstdGrid.md) for the proof.
Compare a header fitting w to a cheaper choice exceeding w.
A grid header with omitted size is always at most as long as
a single-segment header. Therefore the larger, cheaper alternative
must be the grid one. The smaller one is a segment, whose window
equals the output count and satisfies the lower bound. The grid
point computed from that bound exceeds w. Monotonicity and the
ceiling law force it to equal g(w), regardless of the frame.

[WindowJump](../RCompress/Formats/Zstd/WindowJump.lean) proves
this implication. [MenuRows](../RCompress/Formats/Zstd/MenuRows.lean)
instantiates the [two-cap theorem](SeriesPeak.md). Run once at
the least feasible common peak m and once at g(m). The latter
is an optimization query. Each individual candidate still has
to satisfy its own cap and descriptor range. Return unique bills.
To materialize an efficient bill, select at its peak. The path
has linear option visits in the number of frames, including
checking the form flags. Otherwise fall back to the all-peaks
baseline, which is quadratic in the number of frames before
deduplication.

## Where it fails

[ZstdJumpExamples](../RCompress/Cost/ZstdJumpExamples.lean)
exhibits a tight two-point optional instance. It also proves
that two known-size frames with floor 1024 and counts 1025
and 1026 have **three** efficient (header bytes, window) pairs
when size disclosure is required. They are (16,1024), (15,1025)
and (14,1026). Always choosing the two caps above returns only
the first pair. This is a counterexample in the header-selection
problem. The reason is that a cheaper segment can now have any
content count as its peak, independent of the descriptor grid.

## Results

`lake exe ZSeriesStudy` compares the selector with exhaustive
Cartesian products of the per-frame menus. The [ordered
experiments](Data/ZSeriesCases.csv) cover two sets of 4,681
instances each, including zero frames, repeated requests and
infeasible rows. The guarded method matched everywhere. The
unguarded two-cap variant missed 2,964 mixed-policy frontiers.

Run `.lake/build/bin/ZSeriesStudy .research-cache/corpus/*.bin`
using the [validated inputs](ZstdRetarget.md) in a C-locale
shell. Each [series result](Data/ZSeriesCorpus.csv) uses
eleven frame requests of a single encoding mode. The exhaustive
oracle examines up to 2,048 combinations per group. All 20
mode and policy pairs match. Optional size yielded a single
point with 66 header bytes in every group. At external level
1, preserving disclosure gave five points from (93,360448)
to (89,1029744). Requiring counts on the block-local Lean
inputs gave eleven points from (99,4096) to (89,1029744).
The experiment computes the header schedules independently
of the work to open a concatenated input stream. It does not
yet implement that stream traversal.

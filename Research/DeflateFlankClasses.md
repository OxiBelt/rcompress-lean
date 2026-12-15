# At most six interior prices in a constant-width run

Changing one width inside a maximal run breaks it into two
unchanged fragments and a new middle. For a fixed replacement
the contribution of that middle is independent of its location.
If the old width is positive, the remaining price is a sum
of two [seven-coordinate summaries](DeflateSevenProbes.md).
This gives a way to avoid constructing a whole edited book for
every interior site.

## Derivation

[DSideModel](../RCompress/Formats/Deflate/DSideModel.lean)
treats an original run of length n+3. At an interior position,
the fragments have lengths a+1 and b+1 where a+b=n. Their
combined signature is symmetric. Beyond the first short
cases, moving six extra repeats into a long fragment always
adds one full-group coefficient. This operation is injective.
Two inclusions between the shifted class sets give a period
of six in cardinality once n ≥ 11. The remaining finite
cases are checked in the kernel. In the periodic range there
are six classes for even n and five for odd n. The general
upper bound six is reached at n = 12.

[DLocateModel](../RCompress/Formats/Deflate/DLocateModel.lean)
constructs one descriptor per original position. Each gives
the maximal run start, width, repeat count and index within
the run. The proof recovers the exact prefix and suffix.
[DonorFlanks](../RCompress/Formats/Deflate/DonorFlanks.lean)
extends the last run through any equal leading widths of
a newly appended suffix. It proves that equal location keys
for a fixed source, suffix and replacement preserve the zero
groups and all bank coordinates of the edited sequence.
Distinct runs are kept separate. Edge positions, zero runs
and unchanged replacements fall back to their original
indices.

## Negative result

In five consecutive ones, positions one and three have equal
interior keys for a replacement by zero. Appending another
one changes the second fragment lengths. The stale equality
now gives different price statistics. The counterexample is
checked by `Flank.stale`. Reusing the original literal table
without extending the final run across the literal/distance
boundary is unsound.

## Work, oracle and handoff

With u positions the descriptor table uses u entries. Once
the common suffix extension has been computed for the final
run, each interior test needs a lookup, a few bounded
arithmetic operations and equality of fixed-size statistics.
Account for construction, the extra table and the number of
remaining runs. The benefit is small when nearly every site
is an endpoint. Do not assume equal body scores or reuse the
wrong edited wire sequence just because header *prices*
agree.

[DSideStudy](../DSideStudy.lean) compares class counts with
price responses at all lengths 3 through 318.
[DLocateStudy](../DLocateStudy.lean) checks 527,110 site
descriptors on binary and long synthetic inputs.
[DSiteStudy](../DSiteStudy.lean) compares appended-vector
queries against rebuilding the table, then checks signatures
after the actual edit. It tests 147,904 sites and retains
128,917. In 516 source, suffix and replacement groups,
using the old keys would give at least one incorrect merge.

Replay [the class counts](Data/DSide.csv),
[the locator](Data/DLocate.csv) and
[the extension study](Data/DSite.csv) with

```bash
set -eo pipefail
lake exe DSideStudy | cmp - Research/Data/DSide.csv
lake exe DLocateStudy | cmp - Research/Data/DLocate.csv
lake exe DSiteStudy | cmp - Research/Data/DSite.csv
```

# Exact DEFLATE header prices by maximal run

For a fixed pair of canonical data books, [RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7)
encodes the two width vectors as a single string. The earlier
[header oracle](Dynamic.md) tests all 156 command and extra-field
combinations at every row, checks the alphabet by decoding a trial
word and constructs bit strings for the possible suffixes. This study
delays emission, cuts the graph at changes of width and generates only
commands that can fit the prefix.

## Specification and algorithm

[HeaderRuns](../RCompress/Spec/HeaderRuns.lean) introduces numeric
prices. A symbol priced zero is disabled. A run costs its code length
plus its extra-field width. A valid plan encodes a whole target string
from a given previous width. `Plan.encode` and `decode` prove both
directions against the existing bit grammar and canonical alphabet.
`Plan.length` bounds the number of commands by the number of widths.

[HeaderSplit](../RCompress/Spec/HeaderSplit.lean) proves that a
command cannot straddle a change of width. At a true change the first
command cannot reference the previous run, so its previous-width
assumption can be discarded. No split is introduced at the alphabet
boundary unless the width also changes. This preserves legal repeats
crossing from literal/length widths to distance widths.

For each maximal run of length n and value w compute a table for
residual lengths 0 through n−1 with previous width w. For the last
lookup, at length n, use no previous width. At each quantity k the recurrence applies these rules.

* Offer the one-width literal if enabled.
* Offer symbol 16 when the previous width is w, for counts 3 through
  min(k,6).
* For zero, additionally offer 17 for counts 3 through min(k,10)
  and 18 for 11 through min(k,138).
* Read one suffix entry for each enabled offer. Store the least
  total price and its command list. Do not use an impossible suffix.
  The empty suffix has price zero.

[HeaderCandidates](../RCompress/Algorithms/HeaderCandidates.lean)
proves that the direct catalogue covers precisely the possible
productions, including overrun rejection. A first draft passed eager
lists into the gates and formed the unused zero choices. The executable
now passes delayed constructors. [HeaderPiece](../RCompress/Algorithms/HeaderPiece.lean)
proves each array entry correct against every valid comparison plan.
[HeaderPieces](../RCompress/Algorithms/HeaderPieces.lean) concatenates
independent optima. [Quote](../RCompress/Formats/Deflate/Quote.lean)
precomputes the code prices once and constructs the actual bits for
the winning proposal. `equivalent` proves equality of the optional
minimum price for an arbitrary input tree menu. This includes complete
failure of the menu. [Descriptions](../RCompress/Formats/Deflate/Descriptions.lean)
lifts that guarantee to whole trained block byte counts for the
previous three-tree menu. The proof does not mandate identical ties.

**Separation lemma.** [Same.rate_eq](../RCompress/Cost/HeaderColumns.lean)
isolates the symbols needed by one run. For a nonzero width, only its
own direct code and 16 can influence feasibility or price. For zero,
only 0, 16, 17 and 18 matter. This suggests a subsequent exact search
over code-length alphabets, conditioned on the cost of 16.

## Work and experiments

Let N be the total number of widths and Z the number equal to zero.
[HeaderRuns cost bounds](../RCompress/Cost/HeaderRuns.lean) give at
most 5(N−Z) + 141Z candidates per tree before absent symbols are
filtered. At lengths below three only one is considered. The old
enumeration has 156N trials. An individual run needs at most n + 1
price cells, excluding the winning command list. The run can be solved
with a rolling 139-cell suffix cost buffer if reconstruction is handled
separately. The Lean model keeps an array for each run and persistent
command suffixes. The worst case still contains many large zero runs.
No native throughput or peak heap claim follows.

[HeaderRuns.csv](Data/HeaderRuns.csv) uses depth-16 shortest paths
from the [trained codebook study](DynamicBooks.md). The catalogue
counts are per tree, independent of the three alphabets. On sum the
count falls from 49,296 to 343, on alice29.txt from 48,828 to 9,672.
On the empty-input stress case it falls from 40,248 to 26,628.
There is a 256-zero run. Short nonzero runs are a better workload
for this mechanism.

All three computed sizes matched the reference for each full file.
The balanced tree won all 11 comparisons on the corpus. The
repeat-favoring tree won the separate dense and empty examples.
The resulting full corpus blocks matched the previous bytes and
passed both GNU gzip and Lean inflate. The tests include 189 short
problem instances with unavailable codes, the 138/139 and 318
boundaries, and direct comparison of generated command lists.

## Reproduce

Prepare matching [trained blocks and wrappers](DynamicBooks.md).

```bash
set -euo pipefail
lake build
lake test
lake exe HeaderStudy
.lake/build/bin/HeaderStudy .research-cache/corpus/*.bin > .research-cache/header.csv
cmp .research-cache/header.csv Research/Data/HeaderRuns.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  "$v" header runs 16 < "$f" > "$f.guardHeader16.raw"
  cmp "$f.guardHeader16.raw" "$f.dyndp16.raw"
  "$v" inflate 1100000 < "$f.guardHeader16.raw" | cmp - "$f"
  { head -c 10 "$f.index.gz"; cat "$f.guardHeader16.raw"; tail -c 8 "$f.index.gz"; } |
    gzip -dc | cmp - "$f"
done
```

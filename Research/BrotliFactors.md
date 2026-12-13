# Sharing the Brotli auxiliary search across repeat prices

The [complete prefix study](BrotliBooks.md) proves that fixing the
depths of tags 16 and 17 decouples all run prices. Fully separating
the 36 combinations repeats much of the same work. This study
exploits the [transmission order in RFC 7932 §3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.5).

## Scope and interface

`RCompress.Brotli.Run.Aux.Factor.header limit widths` accepts the
same complete main width arrays as `Run.describe`. The theorem
[Factor.exact](../RCompress/Formats/Brotli/FactorWriter.lean)
proves canonical decoding and minimum wire length over all accepted
simple and complex descriptions. It also proves equality of sizes
with the reference algorithm. The two searches may choose distinct
headers when costs tie. The reference algorithm remains executable.

## Derivation

Let a and b be the depths of the nonzero and zero repeat symbols.
Zero means absent. Fix a for the outer loop. In a nonzero run the
price of b cannot matter, even when zeros separate two equal
widths. The previous nonzero anchor was recorded before grouping.
[AuxIsolate](../RCompress/Algorithms/AuxIsolate.lean) proves that all
columns other than 0 and 17 are independent of b and that each
locked repeat column can attempt exactly its prescribed depth.
The budget j is the exact Kraft mass of a suffix.

| Transmission positions in reverse | Scope | Transition attempts per j |
|---|---|---:|
| 15 through 7, 16, 6 | once per a | 61 |
| 17, 5, 0 | once per (a,b) | 13 |
| 4, 3, 2, 1 | once per a | 24 |

The row for 5 has b-independent fees but its suffix can see b.
Memoize those six fees once per a and apply the row separately
to each table. Only after consuming column 0 can the algorithm
forget b. Select a cheapest cell independently at every mass.
One global winning price for every mass would require an additional
dominance argument. The transmitted first three columns may be
skipped and still need the absent-symbol prices. Use the shared
openings after the merge.

[AuxFamily](../RCompress/Algorithms/AuxFamily.lean) proves the
invariant. Every retained cell has some b witnessing its validity,
including the exact fields that imply b. For every b and every
valid competitor at a mass, some retained cell at that mass is no
more expensive. Adding a column whose charge is independent of b
preserves both clauses. [AuxOverlay](../RCompress/Algorithms/AuxOverlay.lean)
replaces simultaneous materialization by a fold over alternatives
with the same tie order. [AuxFactor](../RCompress/Algorithms/AuxFactor.lean)
instantiates the schedule. [FactorOffers](../RCompress/Algorithms/FactorOffers.lean)
reconstructs the fields, including unused positive widths. A
shared interface for admissible alternatives in
[AuxWriter](../RCompress/Formats/Brotli/AuxWriter.lean) and
[OptimalBook](../RCompress/Formats/Brotli/OptimalBook.lean)
propagates these results through both grammar forms.

## Abstract work and storage

[FactorWork](../RCompress/Cost/FactorWork.lean) specifies the job
counts. Each transition probe tests a single depth at one mass,
including failures. An overlay compares two optional cells. A price
query asks for one group at one depth. Query costs can vary with
the number of runs in the group. The affine model assumes a common
charge for those queries.

| Model quantity | Independent grids | Shared tables |
|---|---:|---:|
| Depth probes | 128,304 | 32,274 |
| Overlay cells | 0 | 1,188 |
| Price queries including openings | 4,068 | 828 |
| Maximum final offers including singletons | 126 | 36 |

With charges P, M and F for a probe, overlay and price query, shared
tables win exactly when 1,188 M < 96,030 P + 3,240 F. This model
omits allocation, reconstruction, singleton and simple branches.
For an implementation, retain the right boundary, a running minimum
and two transient rows of 33 cells in the middle. Each winning
entry needs a predecessor depth or a reference to a suffix.
At a merge preserve the chosen b per mass, or rerun the winning
middle problem before reconstruction. Retaining the costs alone
without a witness would lose the ability to emit the selected
suffix. The Lean proof checks the functional fold and list witnesses,
without claiming a fixed allocator footprint.

## Secondary objectives

For a fixed auxiliary alphabet, [RunPenalty](../RCompress/Cost/RunPenalty.lean)
prices a bit at A ≥ 1 units and a command at B ≥ 0. Replace each
active symbol price p by p + (A−1)(p+e) + B, where e is the existing
extra-bit charge. Absent symbols remain absent. After adding e
during the run search the command costs A(p+e) + B. This lets the
same three candidates solve all such linear scalarizations.
A script for n widths has at most n commands. At A = n+1, B = 1
the result minimizes commands among all wire minima **for this
auxiliary code**. [Rebalance](../RCompress/Formats/Brotli/Rebalance.lean)
proves actual acceptance, count bounds and optimality in that scope.

[FixedAux](../RCompress/Algorithms/FixedAux.lean) supplies two
verified controls. The raw control uses only four-bit direct codes.
The preset gives both repeats depth three, zero and widths 4–10
depth four, and the other widths depth five. Both cover all direct
symbols. The power-of-two capacity sums and terminating fields
are checked in Lean.

The [study](../FactorStudy.lean) compares eight choices, restricted
to complex spelling so that the decoder work measure is uniform.

* Raw and preset controls use the same local optimizer.
* Grid and shared select a minimum number of bits in complex form.
* Ties uses the shared winner and resolves its script ties with
  A = n+1, B = 1.
* Fee 1, 4 and 16 respectively reprice every feasible offer in
  the retained shared menu at A = 1 and the indicated B, then
  minimize bits plus B times decoder steps. The menu was pruned
  using pure bit cost. These last three are feasible alternatives
  with no global weighted optimality claim.

## Frontiers and counterexamples

The [frontiers](Data/FactorFrontier.csv) treat each source and
chunk offset as a separate workload using the [same inputs as the
reference study](BrotliBooks.md#workload-results). Smaller is better
in each of three dimensions. Equal points survive. The search proxy
adds the three table counts at unit cost, one query per run for each
of 18 singleton alternatives, and one pass per run per script
repriced. Fixed controls charge two passes over the runs. The decoder
proxy adds transmitted auxiliary fields and width commands. Both
proxies ignore variations in the work per item, byte alignment,
extra arithmetic in the tie rule and any future decoder shortcuts.
The wire dimension is the actual number of header bits.

| Choice | Whole-file bits | Whole-file commands | Chunk bits | Chunk commands | Frontier appearances out of 186 |
|---|---:|---:|---:|---:|---:|
| Raw | 7,994 | 1,894 | 139,030 | 33,095 | 3 |
| Preset | 6,046 | 1,226 | 80,088 | 15,347 | 186 |
| Grid | 4,954 | 1,239 | 63,764 | 15,529 | 0 |
| Shared | 4,954 | 1,239 | 63,764 | 15,529 | 169 |
| Ties | 4,954 | 1,239 | 63,764 | 15,465 | 186 |
| Fee 1 | 4,955 | 1,233 | 63,789 | 15,404 | 19 |
| Fee 4 | 4,973 | 1,226 | 63,888 | 15,347 | 46 |
| Fee 16 | 4,973 | 1,226 | 63,888 | 15,347 | 46 |

The whole-file and chunk populations reuse the same source data.
The five grid/shared wire differences and the 17 further tie
improvements occurred on chunks. Every candidate was decoded and
compared with the requested canonical codewords. The two exact
searches were also compared with the forward oracle on 2,490 short
problems. No native performance is inferred.

The [synthetic cases](Data/FactorExamples.csv) show a limitation
of assuming one unit per command. The main code with 1,024 symbols
of width ten admits a 32-bit singleton header with 15 explicit
fields and 1,024 zero-bit commands. A 42-bit alternative uses ten
fields and six commands. This gives 1,039 versus 16 decoder units
in the model, although a specialized decoder could derive the full
singleton expansion directly.

## Reproduction

Prepare the files using [Corpus](Corpus.md). Run from the repository
root with bytewise filename ordering.

```bash
set -euo pipefail
export LC_ALL=C
lake build FactorStudy AuxStudy
lake exe AuxStudy --oracle
exe=.lake/build/bin/FactorStudy
$exe --examples | cmp - Research/Data/FactorExamples.csv
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/factor-part.csv
    if [ "$first" = yes ]; then head -1 .lake/factor-part.csv; first=no; fi
    tail -n+2 .lake/factor-part.csv
  done
} | cmp - Research/Data/FactorFrontier.csv
```

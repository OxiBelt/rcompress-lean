# Refitting a dynamic DEFLATE header

The [joint header solver](JointHeader.md) minimizes the entire header
for a fixed data-book pair. This candidate seeks most of the benefit
using a bounded number of much simpler run solves. The results below
compare actual encoded bit counts with that oracle. A recovered
optimum in the experiments is distinct from a convergence theorem.

## One step

Take a valid proposal with a complete code-length tree and its
minimum-price sequence of width commands. Convert each command
symbol to its index in RFC transmission order. Set the number of
fields to the greater of four and one past the highest index used.
Train a [seven-bit length-limited tree](PackageMerge.md) on these
indices, leaving zero widths for absent symbols.

This is a different alphabet from the data symbol trees. In this
profile it must fill the complete 128-slot space. The empty and
single-symbol cases of the sparse trainer cannot be transmitted as
they stand. [HeaderFill](../RCompress/Algorithms/HeaderFill.lean)
makes a pair of one-bit codes using unoccupied entries in the
mandatory part of the list. It preserves all active lengths and
the transmitted count. For an empty list of events the chosen
fields are [1,1,0,0].

[HeaderRefit.minimal](../RCompress/Algorithms/HeaderRefit.lean) proves
that the resulting fields attain both the smallest transmitted field
count and the smallest command cost among complete trees covering
this exact command list. The extra bits are unchanged. Every old
command remains available. Optimize the commands again under the
new tree using the [maximal-run solver](HeaderRuns.md). Neither step
increases the complete bit count.

Accept a strict improvement and otherwise keep the earlier proposal.
[HeaderDescent](../RCompress/Algorithms/HeaderDescent.lean) proves
nonincrease for every fuel value, monotonicity in fuel and stability
of the price when the initial price is supplied as fuel. Each
accepted step saves at least one bit. A valid proposal costs at most
14 + 3 × 19 + 14 × 318 = 4,523 bits by the [cost proof](../RCompress/Cost/HeaderRefit.lean).
This is a conservative cap on the passes needed to observe no further
strict decrease. Ties are not explored on that path.

## Starting supports

The [one-seed variant](../RCompress/Formats/Deflate/Refit.lean) starts
from the cheapest of the three original trees. The three-seed variant
independently refits each and keeps the smallest result. It cannot be
worse than refitting the cheapest seed alone. The latter can lose
because symbols absent after a pass generally cannot reappear.

The first synthetic sweep exposed a case where removing repeat symbol
18 makes a different codebook possible. The [six probes](../RCompress/Algorithms/HeaderProbe.lean)
try all nonempty proper subsets of repeat symbols 16, 17 and 18.
Price direct symbols at six units, enabled repeats at two plus their
extras and disable the remaining repeats. A probe is an internal
tariff. Only its command list is used to fit a legal tree. The
rates need not satisfy Kraft capacity. The proof shows every such
trial can be turned into an actual proposal. Apply bounded descent
to these and the three original seeds in stable order.

For any common iteration limit, [chain](../RCompress/Formats/Deflate/Probe.lean)
proves this ordering of complete header lengths.

```text
exact optimum ≤ nine starts ≤ three starts ≤ refit best start ≤ original menu
```

## Observations and negative results

All measurements used at most eight descent passes per start. The
synthetic inputs are literal streams with deterministic histograms.
The three generators are defined in [RefitStudy](../RefitStudy.lean).
The holdout generator was chosen after fixing the probes and evaluated
separately. A further cluster sweep deliberately stresses repeating
frequencies and changing support. These are finite experiments and
are not statistical estimates about a population.

| Family | Cases | Best seed exact | Three seeds exact | Nine starts exact | Worst nine-start gap |
|---|---:|---:|---:|---:|---:|
| [Canterbury](Data/Refit.csv) | 11 | 10 | 11 | 11 | 0 |
| [Design sweep](Data/RefitSynthetic.csv) | 66 | 59 | 65 | 66 | 0 |
| [Holdout](Data/RefitHoldout.csv) | 128 | 97 | 118 | 128 | 0 |
| [Clusters](Data/RefitStress.csv) | 512 | 273 | 432 | 463 | 15 bits |

For n23-step29, the three seeds settle at 292 bits. The joint optimum
uses 281. The three-seed command list has 14 short and nine long zero
commands. The optimal list uses 35 short zero commands and no long
ones. The probes close this gap. For cluster-99, even all nine starts
settle at 344 bits against 329 for the oracle. The resulting complete
dynamic blocks have lengths 100 and 98. All starts were stable in the
observed domain. The cluster sweep has 49 remaining bit gaps, of which
28 change the final byte count. Retain an exact option when a
global certificate is required.

The corpus uses depth-16 fixed-price parses. Three starts and nine
starts both give 706,650 aggregate bytes. One start gives 706,651,
with the extra byte on ptt5. Lean and GNU gzip recovered all 33
corpus results.

## Interpreting the workload records

The two coordinates in the per-input frontier are header bits and
number of run-solver calls. Each call uses the same structural
candidate budget reported in `trials_per_pass`. The baseline evaluates
three trees. Add `one_steps` or `all_steps` respectively. Nine starts
also add `extra_solves`, including one exploratory solve and one
valid-tree solve for each probe. The trace columns record the price
after each step including the final equal price where observed. The
number of solver calls excludes codebook training and allocation. A
pass can have at most 318 commands, 19 histogram entries, a seven-bit
package-merge problem and one run solve. No native timing is inferred.

## Reproduce

Use [the corpus protocol](Corpus.md) and [matching envelopes](BoundedWriter.md).

```bash
set -euo pipefail
lake build
lake test
s=.lake/build/bin/RefitStudy
"$s" .research-cache/corpus/*.bin | cmp - Research/Data/Refit.csv
"$s" --synthetic | cmp - Research/Data/RefitSynthetic.csv
"$s" --holdout | cmp - Research/Data/RefitHoldout.csv
"$s" --stress | cmp - Research/Data/RefitStress.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  for mode in refit multi probe; do
    out="$f.${mode}16.raw"
    "$v" header "$mode" 16 < "$f" > "$out"
    "$v" inflate 1100000 < "$out" | cmp - "$f"
    { head -c 10 "$f.index.gz"; cat "$out"; tail -c 8 "$f.index.gz"; } |
      gzip -dc | cmp - "$f"
  done
done
```

# A two-entry cross-mode Brotli frontier

## Objectives and domain

For a fixed [portable image](BrotliModeStream.md) minimize
serialized length and declared window independently. Sources
stay fixed. Require each resolved address to be preserved.
The destination may require ordinary syntax or permit both
ordinary and extended declarations. The generic `Cost` record
stores bits, zero and window bytes. The unused middle coordinate
makes no assertion about work. A budget on prefix writes is
a [different selection problem](BrotliWindowFront.md).

## Reduction

Let W be the original declared size, D the measured demand
and m the least exponent with size at least min(W,D). If
D exceeds W then only the original exponent is feasible.
Otherwise all valid exponents ≥ m are feasible. In ordinary-only
mode the set can be empty.

[ModeMenu](../RCompress/Formats/Brotli/ModeMenu.lean) constructs
a primary candidate at m, preferring ordinary whenever m ≤ 24.
Use the extended syntax for m > 24 if allowed. Consider one
more ordinary candidate at 16 if m ≤ 16 or 18 otherwise.
Remove it if it is not strictly larger than m or violates
the address pin. Validate both candidates against destination
policy.

[ModeCover](../RCompress/Formats/Brotli/ModeCover.lean)
proves that the primary candidate covers every extended
destination. Every extended header is 14 bits. In ordinary
mode the [whole-file ordering](BrotliModePrice.md) applies.
An ordinary destination with a shorter opening than the
primary is covered by the second candidate. Both comparisons
are valid at every phase and for any number of internal pads.

[ModeFront](../RCompress/Formats/Brotli/ModeFront.lean)
proves exact Pareto membership, decoder success and that
the smallest declared window costs **at most one extra byte**
relative to any admissible choice. If the primary itself
needs an extended header, all choices have the same price.
Otherwise the range between ordinary WBITS lengths is only
six bits. An extended stream ending immediately admits two
optimal ordinary outputs, one at exponent 10 with two bytes
and one at exponent 16 with one byte. Thus neither bound
can be improved for all inputs.

Compute the two [observation keys](BrotliModeRank.md) once.
At query time there are at most two eligibility checks and
four dominance comparisons. This excludes constructing the
image, obtaining the keys, and transmitting the chosen wire.
Consumers requiring alternative tie-breaking need to specify
that separately. The result includes a representative of
each distinct optimal cost.

## Evaluation

`lake exe BMenuStudy` reproduces [the selector grid](Data/BMenu.csv).
For each of the three observed bands, use a real program
with synthetic combinations of all 68 source declarations,
both target policies, zero, one and both neighbors of each
of 53 size thresholds including the threshold itself.
These test policy and arithmetic, without claiming that
each synthetic demand comes from those particular commands.
For each query emit the four header-width choices to price
the alternatives. Enumerate all target declarations and
remove dominated costs by all-pairs comparison. All 65,688
queries agreed. Of these, 13,110 ordinary-only queries
had no result and 5,132 queries had two results.

After generating the [66 reference files](BrotliModeStream.md)
run in a C-locale Bash shell.

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/BMenuStudy .lake/bmenu .research-cache/corpus/*.bin
for f in .lake/bmenu/*.br
do
  brotli -dc < "$f" | cmp - "${f%-*}.bin"
done
```

The [per-file menus](Data/BMenuCorpus.csv) have 40 singleton
frontiers and 26 two-choice frontiers. Every selected candidate
uses ordinary syntax. At the minimum exponent the 44 ordinary
sources grew by eight bytes in aggregate and the 22 extended
sources shrank by 23 bytes. Each larger alternative saves
exactly one byte relative to its own smallest choice.
All 92 targets were checked with the Lean decoder and
Brotli 1.2.0. These outcomes do not establish a preference
for any one tradeoff.

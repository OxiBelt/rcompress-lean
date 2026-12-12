# Forced offsets and routing five live repeat states

This study changes the [endpoint-preserving optimizer](SequenceWire.md)
inside the [complete-frame writer](ZstdGroups.md). Its observable result
is the *same bytes* for every parser, requested block size and input.
The candidates change the number and organization of the operations that
choose the offset values. They leave the FSE bitstream definition alone.

## Independent baseline

The declarative transition rules are in
[Repeat](../RCompress/Formats/Zstd/Repeat.lean). An offset can be
encoded by up to three recent codes or by the explicit value d + 3.
For a fixed list of literal counts and required distances, any reachable
history belongs to a five-entry list. Using a move-to-front anchor
(a,b,c), the list is (a,a,a), (a,a,b), (a,b,a), (a,b,b), (a,b,c).
These entries may coincide. The reference recurrence expands all
possible aliases of each live label and filters the resulting list once
for each entry. It keeps the earliest least-cost predecessor for that
entry. The reference applies a different price at the last sequence.

## Three changes

**1. Detect forced offsets.** For positive d, every request admits the
explicit offset. At positive literal count, a repeat exists precisely
when d equals one of the three actual history entries. At zero count
compare d with the second and third entries, and d + 1 with the first.
The last comparison implies that the first entry exceeds one. This is
the shifted-repeat rule in [RFC 8878 §3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5).
[iff_unique](../RCompress/Algorithms/ForcedOffset.lean) proves the test
equivalent to a singleton list containing the explicit transition.
Perform this bypass on a row with only one input label. Continue with
the same move-to-front anchor update as in the baseline.

**Counterexample.** A unique alias need not give a unique output label.
With history (1,1,1), one literal and distance 2, the sole new state
(2,1,1) appears twice in the next envelope. The original bypass used
a sufficient distinctness test. The generalized `copies` function
computes the exact multiplicity without constructing the envelope.
`jump_eq` preserves the actual list, including all repeated entries.
A later optimization can remove duplicates only with a separate
argument about ties, traceback and future observations.

**2. Route candidates.** For a general row, assign each valid
successor to a slot using its last two history entries. The first
entry is common. When the second equals a, the third distinguishes
slots 0 and 1. Otherwise distinguish a, b and the remaining case
in the third entry. [recover_route](../RCompress/Algorithms/RepeatBins.lean)
proves inversion on the entire envelope, even for a = b. In this
degenerate case slot 1 recovers the possible different third entry c.

Fold from right to left. For each predecessor and each valid alias,
update one of five current winners. Earlier candidates win ties.
The proof relates this operation to the reference `List.minOn?`.
On emission, use at most three anchor comparisons to select the
right five slots, repeating outputs where required. `routed` proves
exact row equality. [step_eq](../RCompress/Algorithms/RepeatFast.lean)
and `fast_eq` compose the bypass and slot schedule. `same_wire` lifts
the result to full frames. Reserve five scratch slots. The reference
candidate list has at most 20 entries. The fused schedule does not
materialize that entire list, but still has lists of up to four aliases,
a live row and traceback storage.

**3. Specialize alias generation.** [mask_eq](../RCompress/Algorithms/AliasMask.lean)
proves the three distance predicates can generate the ordered values
directly. The explicit transition is appended unconditionally for
positive distances. Keep the reference path for zero to obtain equality
on all inputs. Two versions use this same mask. One filters the list,
the other uses the forced shortcut and slot updates. `masked_wire`
proves both preserve the frame, including byte padding.

## A sensitivity result

Use these charges only for the offset-choice stage. The table estimates
a comparison schedule. It omits entropy coding, traceback pointer
allocation, data-dependent cache effects and common anchor and cost
updates. All weights are assumptions. In particular a charge for an
equality of three components need not describe the compiler's actual
order or short-circuit behavior.

For a trace write L for total input labels and M for total expanded
candidates. Let J be bypassed rows, R the remaining rows, H the guard
charge, U the labels on remaining rows and V the candidates routed.
`measurements` proves U + J = L, V + J = M and J + R equals the
request count. There are at most five input labels and 20 candidates
per row. [RepeatWork](../RCompress/Cost/RepeatWork.lean) connects a
tail-recursive event counter to the original recurrence, including
equality with the earlier number of alias attempts.

* A resolver trial costs three units. The baseline tries four per
  label. A mask costs five per label, including the distance and
  literal-count guards. Charge e per full history comparison in a
  filter. Each candidate meets five filters.
* H charges one to inspect row shape and five more on a singleton
  for the forced test. Add five per bypass for computing multiplicity.
* For each routed row charge three anchor tests and five final reads.
  Each candidate costs three slot tests, a read, a price comparison
  and a write. Even early exits pay these fixed allowances. The
  reference gets no extra price comparison charge.

| Proposal | Abstract work |
|---|---|
| Resolve and filter | 12L + 5eM |
| Bypass and route | H + 5J + 8R + 12U + 6V |
| Mask and filter | 5L + 5eM |
| Mask with bypass and routing | H + 5J + 8R + 5U + 6V |

For one positive request with a nonempty coherent input row, a
non-bypassed expansion has at least two candidates. A singleton
expansion would imply a unique label and a forced alias. Explicit
values keep the row live. These facts allow induction over a whole
trace. [executed](../RCompress/Cost/AliasMask.lean) gives the following
results for every successful sequence execution with Q sequences.

* At e = 1, masked filtering saves at least Q units against masked
  routing. At e = 3, masked routing saves at least 4Q against masked
  filtering. Both hold with equality of the emitted frame.
* At e = 2, masked routing strictly wins iff H + 8R < 4V + 10J.
  The branch can go either way. With the initial state and distance
  one, a single leading literal favors the filter. Zero literals
  favor the bypass.
* `mask_gain` removes exactly 7L units from ordinary filtering and
  7U from bypass and routing. `savings` also proves a 4Q improvement
  at e = 3 before mask specialization.

The crossover uses trace totals. A dispatcher that computes those
totals first must pay for the pass. The formulas alone do not justify
free prediction. Under uncertainty, retain both masked schedules and
consider the broader wire, delay and space [frontiers](Data/ZstdGroups.csv).

## Executable evidence

[All 33 workload and block-size pairs](Data/Aliases.csv) retain raw
counts, both pre-mask alternatives and both masked charges. Each pair
uses depth 16. At e = 1 the original resolver and filter beat the
first bypass design on seven pairs. The counterexamples include all
three kennedy.xls rows. At e = 2, after specialization, the slot
method wins on all measured pairs. The proven reversal above still
applies. At width 131,072, 24,419 of 24,516 requests bypass on
alice29.txt, compared with 7,403 of 87,505 on kennedy.xls.
One schedule cannot be inferred from repetition rate alone.

Three thousand trace tests include zero and duplicate states, invalid
distance zero, tied costs, and a wide literal count. 405 singleton
alias tests have duplicated output labels. All 99 new corpus frames
match the earlier priced frames byte for byte. Both the Lean decoder
and Zstandard CLI 1.5.7 reproduced the source on every case.
There are no hardware measurements.

## Reproduce

First prepare the priced streams as in [Zstandard grouping](ZstdGroups.md).

```bash
set -euo pipefail
lake build
lake test
.lake/build/bin/AliasStudy .research-cache/corpus/*.bin > .research-cache/aliases.csv
cmp .research-cache/aliases.csv Research/Data/Aliases.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  for b in 4096 32768 131072; do
    for m in routed mask slots; do
      out="$f.jump-$m-$b-16.zst"
      timeout 120 "$v" zstd-code "$m" "$b" 16 < "$f" > "$out"
      cmp "$out" "$f.group-priced-$b-16.zst"
      "$v" unzstd 1100000 < "$out" | cmp - "$f"
      zstd -qdc < "$out" | cmp - "$f"
    done
  done
done
```

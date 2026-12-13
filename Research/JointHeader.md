# Joint optimization of dynamic DEFLATE headers

**Result.** For fixed transmitted LL and distance width vectors and
legal counts, [Joint.certified](../RCompress/Formats/Deflate/JointHeader.lean)
minimizes header length over every `HeaderSpec .complete` derivation.
This includes the code-length alphabet, the number of transmitted
fields, every direct and repeat command and its extra bits. No
three-tree menu restriction remains. `block_size` lifts the bound to
the padded final block for the same trained books and path.

Scope is important. The solver does not vary the two data trees, the
number of trailing zero data widths, the parse or block boundaries.
The optimizer targets the complete code-length tree profile, including
the exceptions for the *data* trees. The broader canonical profile
requires its own constraint. See the [grammar](Dynamic.md) and
[run decomposition](HeaderRuns.md).

## Derivation

First split the transmitted width vector into maximal equal runs,
allowing a run across the LL/distance split. Let d(s) be the bit length
assigned to code-length symbol s. Zero disables it. A nonzero run with
value w uses only w and 16. A zero run uses only 0, 16, 17 and 18.
Condition on d(16) = r. Then each positive w has an independent
eight-entry table of costs for all runs of w. The zero group is one
joint function of four arguments. A missing cost means no feasible
command expansion and propagates through sums.

[HeaderCost](../RCompress/Spec/HeaderCost.lean) and
[HeaderColumns](../RCompress/Spec/HeaderColumns.lean) derive this
factorization from actual run plans. The conditional costs include
each extra field and may use different commands for different prices.
The mandatory fields in RFC order are 16, 17, 18 and 0. The remaining
symbols are 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1 and 15.

Assign a price d a capacity cost of zero if d = 0 and 2^(7−d)
otherwise. The sum must be exactly 128. [HeaderArea](../RCompress/Spec/HeaderArea.lean)
proves that scattering the declared fields and restoring zeros has
exactly this effect in the independent canonical decoder.

## The algorithm

For each r in 0 through 7, process the optional fields from the
**end** of transmission order. Keep the cheapest solution per exact
occupancy j in 0 through 128. Initially only j = 0 exists. Extend a
solution for j − slots(d) with the run cost of price d. Charge three
more bits for that field whenever the resulting occupancy j is
positive. At zero occupancy all processed fields must be zero, and
the optimal suffix is empty. This accounts for HCLEN exactly. An
internal zero before a later active field still costs three bits.

[HeaderCapacity](../RCompress/Algorithms/HeaderCapacity.lean) proves
each transition, including the condition when a shorter declared
suffix can compete with explicit trailing zeros. [HeaderTable](../RCompress/Algorithms/HeaderTable.lean)
memoizes eight prices per positive symbol and proves that the 129
capacity entries are all exact. For each assignment of the other
three mandatory widths, charge the zero group, look up the remaining
capacity and add 26 fixed bits for HLIT, HDIST, HCLEN and four prices.
An infeasible residual entry can be rejected before pricing zeros.
[HeaderAll](../RCompress/Algorithms/HeaderAll.lean) proves both the
validity of every returned assignment and coverage of any competitor.

Reconstruct the winning header once with the run solver. The wire
proof goes both ways. Every legal serialized header induces a feasible
numeric comparison with no larger price. Every winning numeric solution
can be emitted with exactly its certified cost. The previously available
direct alphabet proves existence in the required domain.

## Cost, counterexamples and reproduction

[JointHeader](../RCompress/Cost/JointHeader.lean) counts 8 × 15 × 129 × 8
= 123,840 optional-field transitions and 4,096 mandatory-field
assignments. The 15 columns need 960 individual positive-price
evaluations. Each such evaluation prices the runs of just one width.
The reference holds two adjacent capacity tables during a step,
including saved width suffixes up to 15 entries; it also builds a list
of up to 4,096 feasible choices. A future minimum reduction can discard
losers online. Neither the 129 cells nor the mandatory-field count
bounds the work of the run solver. On a 318-width input, even a
conservative limit for the zero group alone permits 183,656,448
generated command candidates.

[Paired report](Data/Joint.csv) records the 11 depth-16 trained
book pairs. The `fields` column is a digit string in transmission
order, preserving any leading zeros. `hclen` is the count before
subtracting four. `reachable` counts assignments with available
residual capacity. `valid` also requires a finite zero-group price.
The two trial columns count generated run choices before removing
disabled codes, excluding the capacity search and final replay.
The joint count is 64 times the positive-run trials plus the
reachable count times the zero-run trials. The menu count is three
times the catalogue size.

The optimal header saved 32 to 292 bits across these workloads.
Complete dynamic streams fell from 706,786 to 706,650 bytes.
On sum the header dropped from 1,263 to 971 bits, with 29,144
generated run trials. On alice29.txt the saving was only 36 bits
at 34,628,020 trials. On empty input, 98,093,932 trials bought 13
header bits and two whole bytes. The resulting dynamic block still
costs 12 bytes. The older menu remains a meaningful resource tradeoff.
A smaller header cannot by itself establish higher throughput.

`Checks.Joint` compares 4,515 individual capacity results against
explicit short-vector enumeration. It enumerates all 36,864 possible
four- and five-field assignments for a reduced example. Of these,
211 fill the tree and 124 can express the required widths. The
complete search matches that restricted oracle on this instance.
The universal proof gives full coverage. All 11 corpus encodings
and six small examples passed Lean inflate and GNU gzip.

Prepare the [trained-block inputs and envelopes](DynamicBooks.md)
before the external check.

```bash
set -euo pipefail
lake build
lake test
lake exe JointStudy
.lake/build/bin/JointStudy .research-cache/corpus/*.bin > .research-cache/joint.csv
cmp .research-cache/joint.csv Research/Data/Joint.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  "$v" header joint 16 < "$f" > "$f.joint16.raw"
  "$v" inflate 1100000 < "$f.joint16.raw" | cmp - "$f"
  { head -c 10 "$f.index.gz"; cat "$f.joint16.raw"; tail -c 8 "$f.index.gz"; } |
    gzip -dc | cmp - "$f"
done
```

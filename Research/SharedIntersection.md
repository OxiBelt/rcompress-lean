# Intersect feasible cuts for a single shared dictionary

## Question

Several streams use the same D-byte LZ dictionary and
must keep one common suffix. Each stream may choose its
own destination window, with its own original exponent
and ceiling. Preserve all typed addresses and all other
dictionary tables. The goal here is to test arbitrary cuts
and find the largest common cut. Separate objectives for
the new windows are left visible.

## Algorithm

Use one [cut test](SharedCutTest.md) per client. It records
a cap C, a [gap constraint](SharedGaps.md) on positive cuts
strictly below C, and a possibly different constraint at C.
Zero works without testing a gap.

[CutIntersect](../RCompress/Cost/CutIntersect.lean)
merges two tests as follows.

1. Use the smaller cap.
2. Intersect the two interior constraints.
3. At the new endpoint use a client's original endpoint
   condition only if its cap equals the new cap. Otherwise
   use its interior constraint there. Intersect the results.

This implements exact conjunction and is associative,
commutative and idempotent. [CommonCuts](../RCompress/Cost/CommonCuts.lean)
starts with a free test capped at the full dictionary length
and proves the streaming and grouped reductions agree with
independent existential choice of an exponent per client.
The cap also gives the intended empty-group semantics.

[MaximumCut](../RCompress/Cost/MaximumCut.lean) tests the
endpoint first. When it fails, a free interior allows C−1,
a blocked interior allows zero, and a single exponent
uses the largest power gap through C−1. Thus m clients cost
m bounded-size merges, followed by one maximum query with
at most one gap test and one largest-gap computation.
A balanced tree can group the same operations by the proved
associativity. The compact decision does not reconstruct
the individual data streams.

## Counterexamples

- Different initial exponents in two clients with static
  references exclude every positive *interior* cut. They
  can share the endpoint. With source exponents 10 and 11
  and identical static slacks of 2,048, both clients can
  drop 2,048 bytes. Client 10 must round up to exponent 12.
- With a 3,072-byte dictionary and slacks of 3,073, the same
  two exponents can independently cut 3,072 and 2,048 bytes,
  but the maximum common cut is zero.
- Storing only a maximum does not support future mergers.
  Two states with equal maxima can give different common
  maxima after meeting the same third client. Retaining
  the interior constraint and the largest admitted cut
  *does* suffice. The normalization theorem reconstructs
  the full response function by making that largest cut
  the new bound with an unrestricted endpoint.

See [CommonExamples](../RCompress/Experiments/CommonExamples.lean)
for kernel-checked witnesses. These examples concern address
geometry, before any byte execution.

## Oracle

`lake exe BCommonStudy` compares [4,608 ordered pairs](Data/BCommon.csv).
The harness builds 24 clients per dictionary length, varying
old exponent, LZ floor, pins, static position and multiplicity.
For every c from zero through D, try all five target exponents
per client by direct address comparison. Intersect the resulting
Boolean arrays. Compare every answer with the merged and
normalized tests and the last success with the maximum formula.
Also permute and duplicate a client.

All 7,091,712 queries agreed, including 282,328 feasible cuts.
The smaller individual maximum was incorrect for 410 pairs.
Among 2,976 pairs with blocked interior, 172 admit a positive
endpoint. These counts describe the fixture grid only.

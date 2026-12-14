# Query-optimal header selection

The [two-book writer](DeflateTwoBooks.md) can call an
expensive exact header optimizer twice. A cheaper decision
problem asks which book to query first, and when the second
header can be skipped while emitting **identical bytes**.

## Observations and policy

Treat the two writer calls as independent opaque suppliers.
Calling a supplier returns its complete header bits. The
output must use one of the returned headers. The only
information initially known about the prices x and y is
x ≥ a and y ≥ b. A certificate must be valid even at
the opposite floor. These are bounds in an observation
model. The two actual codebooks can imply stronger joint
constraints.

Let S be strict block cost without the ordinary book's
header. Let N and M be the best compatible costs without
the header, under the ordinary and merged books. They
include the three block bits. Write C(t) = ceil(t/8).
The merged book wins precisely when both tests pass.

```text
M + y < N + x
C(M + y) < C(S + x)
```

Otherwise use the ordinary header. Emit the strict body
if the compatible body on that book saves no bytes.
[HeaderRace](../RCompress/Algorithms/HeaderRace.lean)
proves monotonicity. Raising x or lowering y cannot turn
a merged victory into a loss.

## Which price to inspect

Evaluate both tests first at (a,b).

- If merged wins, read y. If merged still wins at (a,y),
  it wins for every possible x. Otherwise read x too.
- If ordinary wins, read x. If ordinary still wins at
  (x,b), it wins for every possible y. Otherwise read y too.

The first price also resolves the strict tie when ordinary
wins. [HeaderQuery](../RCompress/Cost/HeaderQuery.lean)
proves that each one-call test is necessary and sufficient
for its query order. The unobserved price might equal
its floor and no other header is available for emission.
[HeaderOrder](../RCompress/Cost/HeaderOrder.lean)
proves a stronger pointwise result. A one-query certificate
in either order forces that same winner at (a,b). Thus
choosing at the floors always uses the fewest possible
queries, even compared with the better order in hindsight.
No probability distribution is needed.

## Integration

[HeaderLazy](../RCompress/Algorithms/HeaderLazy.lean)
delays the two suppliers and returns the selected header
together with a charge of one or two calls. [AliasRace](../RCompress/Formats/Deflate/AliasRace.lean)
computes prices using the trained histograms.
[AliasGate](../RCompress/Formats/Deflate/AliasGate.lean)
identifies the emitted bytes with the reference policy
for arbitrary sound floors. The initial implementation
uses 83 on each side. It has no prior knowledge that the
two books may coincide. If the 258 count is zero, this
identity permits bypassing the second solve directly.

Treat a call as one unit only in this model. Actual costs
depend on the width vectors. The list prototype also
repeats pure training subexpressions. A port can retain
both books and the first result, test the second threshold
and perform body emission only once. Do not run both
suppliers eagerly when measuring eliminated calls.

## Evidence

`lake exe DGateStudy --grid` varies the two compatible
prices over 0 through 16, the extra strict cost over 0
through 8, the floors independently over 83 through 85,
and each exact price from its own floor through four
above. The independent comparison evaluates the final
policy for every possible other price. The [585,225 cases](Data/DGateGrid.csv)
cost 889,965 calls with ordinary first, 982,920 with merged
first and 702,435 with the adaptive order.

`lake exe DGateStudy` checks [all sixty actual pairs](Data/DGate.csv)
against the unpruned writer, including actual header bits.
Use `--quick` for the six routine cases. Both ordinary
first and adaptive used 113 calls. Merged first used 120.
Only seven workloads could certify a winner early, all
ordinary. The abstract improvement over fixed order
disappeared in this sample. Tighter per-book bounds may
be more valuable than changing order alone.

# Charge the first command of every width run

The [mandatory positive starts](DeflateWidthLower.md)
bound the price of a code-length alphabet. Zero runs
complicate the same argument. A maximal zero run can
start with a direct 0, code 17 or code 18. The initial
command cannot be 16 because there is no preceding zero.
A direct 0 might be absent from the tree.

## Pooled representative

For the unknown competing header let p name the actual
code prices. Among **active** symbols in {0,17,18},
choose the cheapest. Use that price for the zero-width
letter in an auxiliary alphabet. If all three are absent
keep the zero price and treat the letter as disabled.
In this case an actual zero start would be impossible.

[StartRepresentative](../RCompress/Spec/StartRepresentative.lean)
retains all positive width symbols 1 through 15.
The selected index for zero is distinct from each.
[ZeroStartWidth](../RCompress/Cost/ZeroStartWidth.lean)
proves that this selection of sixteen indices preserves
Kraft feasibility by taking a subset of the original
nineteen. It is irrelevant whether the selected zero
command could encode the whole run alone. Its price
bounds the initial command symbol alone.

[BoundaryLedger](../RCompress/Cost/BoundaryLedger.lean)
marks every change including the first width. Charge one
symbol event per maximal run. Keep the full one-bit
relaxation for the command sequence including extra bits.
Replace just the initial one-bit charges by the least
weighted prefix cost for **all** marked values. The
pooled alphabet is a feasible competitor. This avoids
guessing which zero command each run uses.

[BoundaryFloor](../RCompress/Formats/Deflate/BoundaryFloor.lean)
takes the maximum with the earlier floor.
[QuietGate](../RCompress/Formats/Deflate/QuietGate.lean)
also bypasses the comparison when the count of 258-byte
matches is zero. In that case both trainings agree and
the byte policy always returns the strict encoding.

## Results and engineering scope

The [60 synthetic pairs](Data/DHPair.csv) have 108
stronger bounds out of 120, with 16 exact. Required
header queries went from 97 to 76, or 73 with the
identical-input shortcut. This is an operation count.
It excludes computing the lower bounds themselves.

The [eleven corpus pairs](Data/DHPairCorpus.csv) all
had stronger bounds on both books. Alone these improved
prices saved no calls. Detecting identical histograms
removed nine calls, reducing 21 to 12. A single case
still requires both calls under the available bounds.
On sum.bin the proposed floors were 824 and 828, both
well below the actual 971 bits. This is a limitation
of the bound, independent of the correctness of query
scheduling.

For a port, collect one count per run as the width
vectors are scanned. The two floors can reuse their
one-bit run solve and the positive counts. Only the
second small package-merge training needs a new zero
count. Quiet inputs bypass all comparison work after
the ordinary histogram. The Lean reference recalculates
some functions instead of caching intermediate arrays.

Run `lake exe DHPairStudy` or use `--quick` for six
cases. For the [same corpus inputs](DynamicBooks.md)
run the following comparison.

```bash
set -eo pipefail
export LC_ALL=C
lake build DHPairStudy
.lake/build/bin/DHPairStudy .research-cache/corpus/*.bin | cmp - Research/Data/DHPairCorpus.csv
```

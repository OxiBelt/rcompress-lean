# Mandatory commands inside short runs

The [first-command bound](DeflateRunFloor.md) can miss
much of the cost when many widths repeat just once or
twice. A simple refinement prices whole runs that are
too short to contain any repeat.

## Exact maximum forced prefix

Work with maximal runs across the combined width vector.
The first command in a positive run must send the value
directly. Code 16 would require the same previous width.
It takes at least three more positions after the first
direct command. Hence in a run of one, two **or three**
positive widths every occurrence must be direct. For
zeros, 17 is possible already at three positions, so
only lengths one and two force the entire run to be
direct. In longer cases retain the one representative
from the previous analysis.

[HeaderObligations](../RCompress/Spec/HeaderObligations.lean)
expands this list of required events. [ObligatoryWords](../RCompress/Cost/ObligatoryWords.lean)
proves the charge on short runs. [ObligatoryRuns](../RCompress/Cost/ObligatoryRuns.lean)
uses the split and predecessor-reset theorems at real
value changes. [ShortFloor](../RCompress/Formats/Deflate/ShortFloor.lean)
combines the best previous result with the new price.

[RequestMonotone](../RCompress/Cost/RequestMonotone.lean)
proves that raising valid floors can never increase the
optimal number of opaque header calls. The suggested
order can still change. [ShortGate](../RCompress/Formats/Deflate/ShortGate.lean)
integrates the stronger price and proves both output
identity and the comparison in call count. This does
not bound the total cost of obtaining better estimates.

## Remaining cases

The [synthetic pairs](Data/DHeavy.csv) required 68 calls,
down from 73. In 52 cases a single request sufficed.
Eight needed both under the current information, including
the tail-1 reversal and five flat inputs. Eighteen of the
120 prices matched their respective floors.

The [corpus](Data/DHeavyCorpus.csv) required one request
per file, eleven calls in all. Nine used the identical
training shortcut. The earlier test already handled
ptt5.bin. For sum.bin the ordinary book has a cost of
99,921 bits before its header and the merged book 99,991.
The ordinary header is 971 bits. The new merged bound is
932 bits. Thus 100,892 beats even the competing floor
of 100,923. The actual merged header costs 971. Its
calculation can be skipped on the decision path.

For each input the harness still evaluates both exact
answers so the independent outcome is available. The
reported call counts are for the validated selection
algorithm. Realized wall time and native memory are
separate questions.

## Reproduction and use

Run `lake exe DHeavyStudy` for all synthetic pairs or add
`--quick` to check six. For the [same corpus](DynamicBooks.md)
run

```bash
set -eo pipefail
export LC_ALL=C
lake build DHeavyStudy
.lake/build/bin/DHeavyStudy .research-cache/corpus/*.bin | cmp - Research/Data/DHeavyCorpus.csv
```

A port can add multiplicities directly while scanning
the maximal runs, reusing the uniform-price term across
bounds. The new list contains at most the original
width count. One more 16-position prefix training is
enough. The uniform-price run solve can still dominate
these simple terms. Investigate an arithmetic replacement
before drawing a throughput conclusion.

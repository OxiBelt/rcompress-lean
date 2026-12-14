# Rewrite a Shared Brotli dictionary and stream together

## Result

[TrimCatalog](../RCompress/Formats/Shared/TrimCatalog.lean)
validates the dictionary wire and uses the measured
[decoder](BrotliObserve.md). Its output projection is
extensionally equal to the original Shared decoder on every
input, including failed dictionary reads. Fix the original
window grammar and both static tables and context selection.
Retain a suffix of the LZ dictionary and permit the window
exponent to change. Minimize declared window size and
retained LZ bytes. Keep the input dictionary size policy.

[TrimExact](../RCompress/Formats/Shared/TrimExact.lean)
specifies optimality by the original dictionary relation,
a finite source trace and direct pairwise dominance among
all legal address-preserving changes. The menu equals
this specification in both directions.
[TrimAvailable](../RCompress/Formats/Shared/TrimAvailable.lean)
proves every accepted input has a nonempty menu and at least
one entry requiring no more of either resource than the source.
The number of points is at most 15 in ordinary mode and
53 in extended mode.

[ApplyTrim](../RCompress/Formats/Shared/ApplyTrim.lean)
proves that `Selection.choose` succeeds exactly for efficient
pairs. The result has the same decoded output and a canonical
dictionary wire. The stream may grow or shrink with the WBITS
change. These theorems concern addresses, including unused
static table order, and give no optimum among unrestricted
content-dependent rewrites.

## Port contract

1. Parse the validated dictionary file into its LZ length and
   byte span, its tables and the selected contexts. Keep the
   identity of both original buffers until emission completes.
2. Use `Selection.plan` once to obtain a report and the source
   bytes. Retain the report after delivering decoded data.
   Use the [interval formula](BrotliTrade.md) to publish the
   available exponents, keeping a separate menu per resource.
3. After the caller selects a point, emit the
   [dictionary suffix patch](BrotliKeepSuffix.md) and
   [window edit](FirstAlignment.md). `Catalog.write` assumes
   the *same validated buffers and a menu entry*. Use
   `Selection.choose` at an untrusted byte boundary.
   A port can avoid the second parse if validated views
   cannot outlive or change their underlying buffers.
4. Store or deliver the two artifacts as a pair. A file
   referenced by unrelated streams cannot be replaced
   without a separate analysis. Containers and external
   provisioning need their own operations.

## Evidence

Run `lake exe BChangeStudy .lake/change-cases` for the
[24 selected rewrites](Data/BChange.csv) on twelve
constructed inputs. The script checks all lane widths in
{0,1,7,32} against the 16-lane result, invalid exponents,
short credit and truncation of both inputs. Two examples
illustrate why the pair search is necessary.

* At a window of 1,008 and a dictionary of 1,000, a
  static reference at position 1,800 also permits a
  2,032-byte window with 208 retained bytes. A second
  reference four positions later eliminates that overshoot.
* With a 4,096-byte prefix and a static word at position
  5,000, there are four efficient pairs. Retaining only
  104 bytes requires an 8,176-byte declaration. All four
  compressed streams have the same byte length.

After generating the [22 external inputs](BrotliObserve.md),
use the following Bash commands.

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/BChangeStudy .lake/change-corpus .research-cache/corpus/*.bin
for f in .lake/change-{cases,corpus}/*.br
do
  if test -s "${f%.br}.raw"; then
    brotli -dc -D "${f%.br}.raw" < "$f" | cmp - "${f%-*}.bin"
  else
    brotli -dc < "$f" | cmp - "${f%-*}.bin"
  fi
done
```

The [corpus](Data/BChangeCorpus.csv) has one efficient pair
per input. Original dictionary files totaled 360,602 bytes
when charged separately. New files total 316,150 bytes,
including the changes in integer width. Stream sizes went
from 1,031,747 to 1,031,749 bytes in aggregate.
Brotli CLI 1.2.0 decoded all 46 targets using the retained
**raw** LZ dictionaries or no dictionary at zero length.
Lean reads and checks the serialized RFC 9841 files.
The CLI does not serve as a reference implementation for
that dictionary serialization. These examples avoid
cross-boundary LZ references. They do not settle the
[previous crossing discrepancy](SharedDictionary.md).

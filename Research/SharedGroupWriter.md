# One shared dictionary and multiple data streams

## API and proof contract

Each input contains bytes and a separate output credit.
All refer to the same dictionary bytes. A valid plan
requires complete validation of the dictionary and of
each data stream. Even a group with no data streams
requires a valid dictionary. Retain input order, including
duplicates.

[GroupCatalog](../RCompress/Formats/Shared/GroupCatalog.lean)
parses the dictionary once and gathers one measurement per
input. The domain theorem equates success to a dictionary
wire and acceptance of each individual stream under that
file. [GroupValid](../RCompress/Formats/Shared/GroupValid.lean)
recovers the site derivations and their exact client forms.
A group's selection uses the [sum or peak policy](SharedGroupPrices.md)
to obtain efficient cuts. Chosen exponents give a legal
assignment and each stream meets the criteria for
[suffix execution](BrotliKeepSuffix.md).

A group cut need only be feasible for a single client. It
need not occur in that client's individual Pareto set.
For instance, two PTT5 clients below can individually discard
the LZ dictionary. They still decode with the suffix required
by the third file. Requiring individual efficiency before
accepting the shared solution would reject this result.

[WriteGroup](../RCompress/Formats/Shared/WriteGroup.lean)
computes a single dictionary patch, then selects one window
per stream and applies the indexed edit. `Group.rewrite`
validates before use. Its success domain is exactly the
requested frontier. Every successful rewrite preserves
the entire ordered list of limits and outputs. The
serialized dictionary shrinks by at least the chosen cut.
The theorem includes repeated inputs and retains silent
transform and metadata behavior.

## Cost and handoff

Use an immutable input identity to bind a validated batch to
the dictionary and source buffers. An external `Batch.emit`
call with mismatched data has no guarantee. The Lean
prototype keeps decoded outputs for comparison. A port can
avoid retaining them when it needs only the reports after
validation. Final emission uses up to eleven replacement
dictionary bytes and one aligned suffix plus each stream's
header repair. The selected summaries do not predict the
total encoded length. The two resource policies concern
window capacity and retained dictionary bytes only.
Neither changes container directories or dictionary
references in enclosing applications.

## Results

`lake exe BFilesStudy .lake/bfiles-cases` exercises
[five constructed groups](Data/BFiles.csv), including independent
policy rejection, invalid dictionary, unparseable trailing
client, repeated client and a group with no streams.
Regenerate [the external fixtures](BrotliObserve.md), then run

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/BFilesStudy .lake/bfiles-corpus .research-cache/corpus/*.bin
for f in .lake/bfiles-{cases,corpus}/*.br
do
  raw="${f%-*}.raw"
  if test -s "$raw"; then
    brotli -dc -D "$raw" < "$f" | cmp - "${f%.br}.bin"
  else
    brotli -dc < "$f" | cmp - "${f%.br}.bin"
  fi
done
```

For [all 22 clients](Data/BFilesCorpus.csv) sharing one 16,384-byte
LZ prefix there is no positive common cut. The smaller
declarations still reduce the sum of the original windows.
For a three-client subset with no static accesses the algorithm
cuts 11,679 bytes. The remaining 4,705 bytes work for all
three, including the two that individually permit a cut to zero.
The name `no-words` identifies this measured subset. It is
selected after observation and is not a prevalence estimate.

All 42 emitted client wires across both studies decoded
externally using Brotli 1.2.0 with the retained raw suffix
or without one at zero bytes. Lean checks the actual
serialized shared files with `Shared.decompress`.

# A rolling Brotli decoder and a checkpoint information bound

This is the growing-history implementation of the
[resumable machine](BrotliResume.md). It handles normal Brotli and
the modeled Shared Brotli streams, including raw and serialized
dictionaries, large windows, transforms and continuation from the
dictionary. The split and history lower bounds concern different
resources.

## State and transition contract

Keep an absolute delivered count, the growing circular history, the
current output array, recent distances and the state corresponding to
the checkpoint. Keep just the payload's relevant coding and category
information with a body stage. The saved suffix is the exact unread
bit list. The decoder advances through complete productions. A pause
can also result from invalid data or exhausted credit. Successful
EOF requires the final stage and fewer than eight zero bits left.

[RollingState](../RCompress/Formats/Brotli/RollingState.lean)
relates each of the five states to the earlier decoder, with a
logical prefix representing bytes already delivered. That prefix
is a proof parameter. The streaming state does not contain it.
[RollingRead](../RCompress/Formats/Brotli/RollingRead.lean)
simulates each bit-level step in both directions. Commands obtain
their two previous bytes from the bank and validate references
before materialization. [RollingPump](../RCompress/Formats/Brotli/RollingPump.lean)
uses the earlier decrease proof with matching rank, demand, output
size and unread input. [RollingFeed](../RCompress/Formats/Brotli/RollingFeed.lean)
proves acceptance exactly for the independent stream relation
under an output limit, across every partition of the input. It
includes empty input calls, invalid inputs and trailing bytes.
The recursive machine retains no successful alternative to try on
a later error.

After a receive, the current output can be consumed and the machine
drained. A drain preserves the reference checkpoint and accounts
for exactly the newly delivered prefix. The resulting output
buffer is empty. The ring has min(window, bytes delivered) logical
cells on standard streams. A 62-bit window does not cause a
reservation of that many cells. The bank representation, dictionary
crossover and split copy equations are in [Growing history](BrotliHistory.md).

The simple simulation keeps the input state alive to express rollback.
[RollingAdvance](../RCompress/Pipeline/RollingAdvance.lean) separates
the output gate and progress test from a successful command's
commit. [RollingFast](../RCompress/Pipeline/RollingFast.lean)
implements a tail-recursive loop that has the same exact result.
Releasing the previous array reference before committing is intended
to allow destructive reuse when ownership is unique. Physical
allocation and generated-code behavior are outside the theorem.

[RollingPreview](../RCompress/Pipeline/RollingPreview.lean) provides
a nondestructive request for the next k bytes, including prefixes
in a pending raw block or in a literal insertion whose reference
has not yet arrived. It gives the same result as slicing at the
absolute delivered position in the full-history implementation.
Every successful continuation agrees. A preview does not advance
the state or authorize duplicate delivery. Track any provisionally
consumed prefix separately if using it.

## Wire-level necessity of history information

Fix an ordinary window and any n between two and its full size.
Transmit arbitrary n bytes X in nonfinal stored blocks, ending
at a byte boundary. Then send the **same continuation for every X**,
a single coded block with distance n and length n. The complete
output is X followed by X.

[EchoWire](../RCompress/Formats/Brotli/EchoWire.lean) proves the
construction through every ordinary window size, including lengths
above one stored block. [EchoCut](../RCompress/Spec/EchoCut.lean)
proves that exactly X has been committed at the cut, the unread
suffix is empty, and the drained ring retains exactly n bytes
equal to X. [EchoLower](../RCompress/Cost/EchoLower.lean) proves
that any checkpoint supporting arbitrary valid continuations of
these prefixes must distinguish at least 2^(8n) possible states.
In particular the ring payload meets the information bound at these
cuts. This does not assert minimality of the entire decoder state,
which also contains control information. The premise excludes
rereading past input, past output or another copy of X without
charging it to saved state. The lower bound uses ordinary windows.
The decoder equivalence also covers extended windows.

## Driver

```bash
lake build Pipe
p=.lake/build/bin/Pipe
$p br 4096 1100000 < input.br > output.bin
$p br-shared 4096 1100000 < large-window.br > output.bin
$p br-shared 512 1100000 raw dictionary.bin < shared.br > output.bin
$p br-shared 512 1100000 serialized dictionary.sbr < shared.br > output.bin
```

The first number is a positive read size in bytes and the second is
the absolute output limit. Each input delivery calls `Cursor.feed`,
writes and flushes complete pending output and calls `Cursor.drain`.
The loop verifies EOF with `Cursor.finish`. Exit status 1 denotes
usage, 7 denotes dictionary failure and 9 covers invalid, unfinished
or over-budget Brotli input. As with the other modes, bytes already
written are provisional until successful EOF. The command uses the
full distance profile. It does not silently intersect it with the
[narrow implementation profile](BrotliCutoff.md).

## What remains costly

The ring bound excludes dictionaries, the pending bit suffix,
coding metadata, the current delivery array and temporary parsed
objects. At this milestone an unfinished production is retained
and tried again. A long stored block, coding header or insertion
can require many retries. An irrecoverably invalid pending
production can keep accumulating input until EOF. The output
limit bounds decoded bytes but does not cap that input. One
completed instruction or one input chunk can also expose much
more output than its compressed size suggests. The current
`Pipe` mode drains complete productions at input-delivery
boundaries. It does not yet implement arbitrary quota pulls
within those productions.

## Experiments

[Rolling.csv](Data/Rolling.csv) uses all 44 reference streams
at qualities 0, 4, 6 and 11. For each file and quality compare
call count, bytes of input before the first committed output,
maximum bits presented in a single call, maximum pending output
and cumulative previously offered bits. Count unread bits once
per additional call, whether or not they are all inspected.
This measures repeated exposure and excludes any cost estimate
for traversing the bit list or interpreting individual fields.

| Input width | Calls, summed | Latest first output by input byte | Largest input with suffix, bits | Largest output array, bytes | Reoffered bits, summed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 64 | 39,662 | 4,800 | 38,372 | 53,052 | 3,758,878 |
| 512 | 4,977 | 5,120 | 40,932 | 55,149 | 456,409 |
| 4,096 | 642 | 8,192 | 65,508 | 89,873 | 40,979 |
| 16,384 | 180 | 16,384 | 131,134 | 316,031 | 1,444 |

All 176 points are nondominated on the five axes, including ties.
Every compressed file in this set selected a window large enough to
retain its complete output. The data demonstrate partition behavior
without establishing history savings on those files.

[RollingSamples.csv](Data/RollingSamples.csv) contains targeted
counterexamples. One-byte deliveries of a 2,048-byte stored block
reoffered 16,775,190 bits and first committed output on input byte
2,051. A 13-byte modeled Shared Brotli copy yielded 1,048,576 bytes
in a single pending array while retaining 65,520 after drain.
A 10-bit window retained 1,008 of 2,048 stored bytes. The copy
example uses a crossing covered by the earlier
[interoperability qualification](SharedDictionary.md#reproduction-and-interoperability).

[Small partition checks](../Checks/RollingSplits.lean) compare the
unread suffix, control rank, demand, previews, output, ring and
final result at 3,930 partitions. The driver recovered 44 complete
streams at 4 KiB, 44 reference prefixes and 11 raw-dictionary
prefixes with one-byte reads, all 18 saturated-dictionary controls
and crossings with seven-byte reads, and six serialized-dictionary
fixtures. Brotli CLI 1.2.0 recovered all nine generated echo
examples. The largest repeats 262,128 bytes using a 15-byte
continuation. The 65,536 and 65,537 cases straddle a block cut.

## Replay

Follow the [corpus protocol](Corpus.md) including the Brotli and
shared dictionary files. Run this from the root.

```bash
set -euo pipefail
export LC_ALL=C
lake build Pipe RollingStudy HistoryStudy
p=.lake/build/bin/Pipe
s=.lake/build/bin/RollingStudy
$s --samples | cmp - Research/Data/RollingSamples.csv
$s --vectors .lake/echo
$s --dict .lake/custom
.lake/build/bin/HistoryStudy --vectors .lake/history
for f in .lake/echo/*.br
do
  $p br 4096 524256 < "$f" | cmp - "${f%.br}.bin"
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
for f in .lake/custom/*.br
do
  $p br-shared 1 6 serialized .lake/custom/custom.dict < "$f" | cmp - "${f%.br}.bin"
done
for f in .lake/history/*.br
do
  $p br-shared 7 3100 raw "${f%.br}.dict" < "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $s "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    for q in 0 4 6 11
    do
      $p br 4096 1100000 < "$f.$q.br" | cmp - "$f"
      $p br 1 2048 < "${f%.bin}.head.$q.br" | cmp - "${f%.bin}.head"
    done
    d="${f%.bin}.head"
    $p br-shared 1 2048 raw "$d" < "$d.dict.br" | cmp - "$d"
  done
} | cmp - Research/Data/Rolling.csv
```

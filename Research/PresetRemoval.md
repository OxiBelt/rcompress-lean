# Removing a zlib dictionary dependency

[Payload-preserving transfer](WrapperTransfer.md) cannot
move a field that reads a preset into a gzip member with
empty history. This algorithm changes the token sequence
locally and then emits one complete fixed or trained block.
It handles any zlib input in the modeled profile, including
true references into an external dictionary.

## One edit

Suppose the output so far has length b and the next copy
has distance d and length n. If d ≤ b, keep the token.
Otherwise the copy begins in the preset. Its external
portion has length

    e = min(n, d−b).

Copy e dictionary bytes into literal tokens. The start is
|dictionary|−(d−b), with b measured relative to the output. Use the following
rule for r = n−e remaining bytes.

| r | Action |
|---:|---|
| 0 | No further token |
| 1 or 2 | Emit the first r output bytes as literals |
| 3 or more | Emit a copy at distance d and length r |

For r > 0, b+e equals d and the next source address is
position zero of the generated output. If the residual
fits a copy, its history is now sufficient. If it is too
short for a DEFLATE copy, it reads exactly the initial r
output bytes. Even if those bytes are produced inside this
very token, the source is determined by the original input.

`Detach.head` proves the external slice. `split` transports
the copy relation after that slice. `tail_start` proves the
residual identity, and `localCopy` removes unnecessary
history from a copy with an internal source. The two-byte
preview is independent of this edit. At most two literal or
source lookups determine it. If the opening is a distance-one
copy, use the first byte again. If a literal is followed by a
copy at distance d > 1, use prior distance d−1 for the next
byte. `firstTwo` and `preview_eq` prove exactly the first
min(2, output length) bytes, including an empty input.

`correct` and `path` compose individual edits.
`preserves` proves the detached parse expands from empty
history to the original output. No generated message buffer
is required to choose these replacement tokens.

## Uniform cost bounds

Use an indexed dictionary and stop inspecting tokens at
the first boundary with b ≥ 32768. From then on the entire
suffix is independent of the preset. The accumulator stores
the changed token prefix in reverse order and eventually
appends the untouched token tail. The work of emitting new
entropy fields is a separate full sequence pass.

The local cost model records dictionary bytes converted,
new literals in changed tokens and net token growth.
Let g be token growth and L the original token size. Each
step satisfies

    reads ≤ min(L, max(0,32768−b))
    emitted ≤ min(L, max(0,32770−b))
    258g ≤ 257 min(L, max(0,32770−b)).

In the all-literal case, growth is n−1 and n ≤ 258.
The extra allowance of two covers the subminimum residual.
With a retained copy, growth is e and e ≤ n−3.
`bound`, `budget` and `measured` give the local bounds,
their composition and the exact length of the new parse.
The total bounds are **32768 external bytes, 32770 new
literals and 32642 additional tokens**. The external byte
count excludes validation of the supplied dictionary,
its conversion to an array and up to two preview accesses.

`sharp` certifies a simultaneous witness for all three
bounds. Start with 32768 bytes of history and use 127
copies of length 258 at distance 32768. Emit a final
copy of length four at the same distance. Its last two
bytes come from the start of the output. This takes
128 input tokens to 32770 literals. The proof works for
every array of at least 32768 bytes and establishes that
the input is legal.

## From tokens to a valid member

The sender first validates the zlib header, preset binding,
body and trailer using the [input view](ZlibRebind.md).
If the minimum external requirement is zero, retain the raw
payload. Otherwise compare the trained dynamic encoding
against the exact size of fixed coding for the new tokens.
`emit_ok` proves the smaller payload length and bit-stream
validity. No stored alternative is assumed available without
regenerating the bytes. `rawValid`, `decoded` and
`admission` prove equality of output and that conversion
is available exactly on valid inputs within the supplied
output quota. Use the existing [default gzip header and
computed trailer](WrapperTransfer.md).

## Results

The oracle compared 45360 crossing traces and two empty
or singleton controls with direct bytewise copying.
The [15 controlled cases](Data/DetachedTests.csv) include
all short residuals and both extremal dictionary contents.
For the simultaneous cost witness on varied bytes, the
original raw body takes 418 bytes **with a separate preset**.
After removal the fixed candidate is 34557 and the trained
candidate is 32818. With all dictionary bytes equal the
trained candidate is 4112. This poor result motivates
recovering new local matches in a bounded prefix.

On [11 reference files](Data/DetachedCorpus.csv) the parse
grew from 221223 tokens to 266940, with 52420 external
bytes and 52426 newly introduced literals. The original
dictionary-backed payloads total 352586 bytes. The
dictionary-free bodies total 378362, all trained, and
the gzip members total 378560 bytes. All 26 complete
members passed both the Lean reader and independent
GNU gzip 1.14 decoding. The original [cold provisioning
account](ZlibRebind.md) includes the values or the preset.
Report that cost separately from any wire-size change.

First prepare the [zlib reference streams](ZlibRebind.md).
Then run

```bash
set -euo pipefail
lake build DetachStudy Pipe
lake exe DetachStudy --oracle | grep '45360 crossing traces and 2 empty or singleton cases'
lake exe DetachStudy .lake/detach | cmp - Research/Data/DetachedTests.csv
for f in .lake/detach/*.gz
do
  .lake/build/bin/Pipe gzip 4096 33000 < "$f" | cmp - "${f%.gz}.bin"
done
.lake/build/bin/DetachStudy .research-cache/nopreset-fixtures | cmp - Research/Data/DetachedTests.csv
.lake/build/bin/DetachStudy .research-cache/nopreset-corpus .research-cache/zlib-bind/*.zz | cmp - Research/Data/DetachedCorpus.csv
set -euo pipefail
for f in .research-cache/nopreset-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
  echo "$f"
done
```

## Handoff

Retain the original binding until validation completes.
Do not clip a short residual to length three or silently
drop it. Track the output position across block boundaries,
independently of the number of replacement tokens.
Preserving the remaining tokens does not preserve the
original Huffman bit fields. This prototype re-encodes the
result as a single block. Include table training, all
token visits and the new block header in any cost model.
If the preset is already available to the receiver,
first consider keeping the original zlib representation.

# Rebinding a zlib preset to selected values

A [fixed parse](HistoryCredit.md) can require a large dictionary
extent while reading only a small fraction of the bytes in that
extent. This is an experiment in **one-message provisioning**.
The sender has a complete original zlib stream and any original
preset. The receiver gets a new standard zlib stream and a
separate ordered list of values. Both understand how to form
a surrogate dictionary. An ordinary zlib decoder can use that
reconstructed dictionary directly.

The value list is out of band. Appending it to the zlib stream
would violate the exact-consumption contract. The raw DEFLATE
payload never changes. A preinstalled shared dictionary can
have zero marginal delivery cost, in which case any value list
costs additional bytes. The method targets contexts where
provisioning a complete dictionary is expensive and reading
the parse ahead of decompression is acceptable.

## Algorithm

The input verifier checks the [zlib opening](ZlibMinimum.md),
including the full original dictionary identifier when
required. It reserves the data trailer, parses the raw field
once, and verifies the sparse summary against the trailer.
`Bind.Source` requires the raw grammar, active history, exact
token parse, length budget, output summary and complete wire
decomposition. `read_iff` and `available` prove the verifier
succeeds exactly on streams accepted by the original zlib
decoder under the same resource limit.

The sender takes these steps.

1. Compute S, the maximum pre-output history requirement, and
   D, the maximum distance. If S = 0, clear FDICT. No side
   information or external preset is needed.
2. Otherwise identify the set of distinct external bytes
   touched by the tokens. Send their values in increasing
   backward index order. Rebuild the last S history bytes
   with all untouched positions set to zero.
3. Choose the [smallest legal window](WrapperTransfer.md) for
   D, preserve the compression level hint and recompute FCHECK.
   If a dictionary is selected, set DICTID to the Adler-32 of
   the entire surrogate. Retain the exact raw field and the
   original data checksum.

`Source.replace` proves expansion equality under the changed
binding. `Source.sends` certifies the new stream. `Source.keeps`
proves the inspector recovers the unchanged payload including
the final padding bits. `Source.measured` bounds S by both the
original history length and 32768 and proves the exact number
of bytes in each field. The smaller advertised window does
not truncate the DICTID input.

The receiver reads the opening and the optional identifier,
isolates the raw body and infers the same addresses from its
unexpanded tokens. `peel` only discovers the inputs needed
for binding. It does not grant validity. Bound S before
allocating the surrogate and check the side length. Rebuild
the dictionary and call the standard verified zlib decoder,
including the normal identifier, window and trailer checks.
`exposed`, `Source.readback` and `Source.delivered` prove
the reconstruction. `roundtrip` proves that a successful
send identifies the exact source output at the receiver
for arbitrary refill width and sufficient output credit.

## Cost model

For N compressed bytes, T tokens and m touched dictionary
values, the transmitted size is the new stream length plus
m external bytes, before any side framing. The wire length
is unchanged when the flag remains the same and drops by
four if FDICT can be cleared. Extraction uses the
[bounded marking pass](HistoryCredit.md). The sender also
pays for input validation, including the original preset.
The receiver parses the compressed field to infer addresses
and then processes it again in the ordinary decoder.
Counting and slicing the lists adds linear scans. The
surrogate itself costs S bytes plus array overhead. An
address set, token storage and parse state are additional.
No claim is made about reduced peak memory or native speed.

The fixed-parse lower bound assumes the value list is the
only channel carrying information about the dictionary.
This experiment exposes a new identifier and a data
checksum as well. Do not carry the lower bound over to
schemes that exploit those fields as side information.

## Evidence

Each workload uses the first floor(n/2) bytes of a
[Canterbury file](Corpus.md) as preset, and the rest as the
message. The reference compressor is zlib 1.3.2 at level 6,
called through its Python binding solely for vectors. This
parse family differs from the Lean greedy experiment.
The [11 rows](Data/BindCorpus.csv) preserve each raw body
and account for the following totals.

| Field | Bytes |
|---|---:|
| Original presets | 1405389 |
| Original messages | 1405395 |
| Input zlib streams | 352696 |
| Rebound zlib streams | 352696 |
| Reconstructed dictionaries | 219170 |
| Separate values | 43291 |

In these cases the total cold transfer of stream plus side
values is 395987 bytes, before framing. The comparison with
full original presets is meaningful only when those presets
would otherwise be transferred too.

The [12 controlled fixtures](Data/BindVectors.csv) include
one short match at distance 32768 needing just three values,
maximum-length and overlapping matches, absent and unused
presets, and empty outputs. Controls check missing presets,
corrupted identifiers and trailers, short and long side
messages, a changed byte and inadequate quotas. These
examples do not imply detection of every changed dictionary.
All 23 outputs also decoded independently with zlib 1.3.2
or pigz 2.8.

```bash
set -euo pipefail
r=.research-cache/zlib-bind
mkdir -p "$r"
for src in .research-cache/corpus/*.bin
do
  name=${src##*/}
  mid=$(( $(wc -c < "$src") / 2 ))
  head -c "$mid" "$src" > "$r/$name.dict"
  tail -c "+$((mid+1))" "$src" > "$r/$name.bin"
  python3 -c 'import sys,zlib; z=zlib.compressobj(6,zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(z.compress(sys.stdin.buffer.read())+z.flush())' "$r/$name.dict" < "$r/$name.bin" > "$r/$name.zz"
done
lake build BindStudy Pipe
lake exe BindStudy .lake/rebound | cmp - Research/Data/BindVectors.csv
for f in .lake/rebound/*.zz
do
  .lake/build/bin/Pipe zlib 3 258 "${f%.zz}.dict" < "$f" | cmp - "${f%.zz}.bin"
done
.lake/build/bin/BindStudy .research-cache/bind-samples | cmp - Research/Data/BindVectors.csv
.lake/build/bin/BindStudy .research-cache/bind-outputs .research-cache/zlib-bind/*.zz | cmp - Research/Data/BindCorpus.csv
set -euo pipefail
for f in .research-cache/bind-{samples,outputs}/*.zz
do
  key=${f%.zz}
  if test -s "$key.dict"
  then
    python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' "$key.dict" < "$f" | cmp - "$key.bin"
  else
    pigz -dc < "$f" | cmp - "$key.bin"
  fi
  echo "$key"
done
```

## Implementation handoff

Keep the original binding through successful input validation.
Only then compute the new value set. Store byte positions
relative to the last byte of the preset, with zero denoting
that byte. Bind the value channel to the exact compressed
field and reconstruction convention. Never infer the whole
dictionary from the identifier alone. Retain a direct
decoder for cases where a full preset is already available.

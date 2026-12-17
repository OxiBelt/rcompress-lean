# Public corpus protocol

Use the [Canterbury Corpus](https://corpus.canterbury.ac.nz/descriptions/)
as an independent input source. The compressed archive and unpacked
members stay in the ignored workspace cache. Treat every member as data.
Do not execute any member.

```bash
set -euo pipefail
mkdir -p .research-cache/corpus
cd .research-cache/corpus
curl -fLSs https://corpus.canterbury.ac.nz/resources/cantrbry.tar.gz -o ../cantrbry.tar.gz
printf '%s  %s\n' f140e8a5b73d3f53198555a63bfb827889394a42f20825df33c810c3d5e3f8fb \
  ../cantrbry.tar.gz | sha256sum -c -
for f in alice29.txt asyoulik.txt cp.html fields.c grammar.lsp kennedy.xls \
         lcet10.txt plrabn12.txt ptt5 sum xargs.1; do
  tar -xOzf ../cantrbry.tar.gz -- "$f" > "$f.bin"
  head -c 2048 "$f.bin" > "$f.head"
  for level in 1 3 9 19; do
    zstd -q -"$level" -c "$f.head" > "$f.head.$level.zst"
    ../../.lake/build/bin/Vectors unzstd 2048 < "$f.head.$level.zst" | cmp - "$f.head"
  done
  zstd -q -3 -c "$f.bin" > "$f.bin.3.zst"
done
```

## Original list-history evaluator

All 44 separate prefix vectors decoded byte-for-byte. At level 3 on
complete files, six passed and five reached the 120-second per-file
qualification cap. Up to six checks ran concurrently. This is a
reproducibility limit. It is not a native throughput comparison. Use
`timeout 120 ../../.lake/build/bin/Vectors unzstd 1100000 < "$f.bin.3.zst" | cmp - "$f.bin"`
to repeat the full-member check.

| Outcome | Members |
|---|---|
| Pass | asyoulik.txt, cp.html, fields.c, grammar.lsp, sum, xargs.1 |
| Timeout | alice29.txt, kennedy.xls, lcet10.txt, plrabn12.txt, ptt5 |

The model repeatedly computes history lengths, appends lists and
traverses the source for each periodic lane. An indexed history with
a proved relation to the list semantics is the next candidate. Retain
these original outcomes even if a revised evaluator passes.

## Indexed history qualification

At the indexed-history milestone, all 11 level-three inputs were
reused without regeneration. Each passed under the original limit.
Levels 1, 9 and 19 were added. After the final window refinement, repeat
all 44 checks and an additional 11 unknown-size, 16 KiB-window checks.
All passed. The member sizes total 2,810,784 bytes per complete pass.

```bash
# Run from .research-cache/corpus with the members prepared above.
set -euo pipefail
for f in *.bin; do
  for level in 1 3 9 19; do
    if test "$level" != 3; then
      zstd -q -"$level" -c "$f" > "$f.$level.zst"
    fi
    timeout 120 ../../.lake/build/bin/Vectors unzstd 1100000 \
      < "$f.$level.zst" | cmp - "$f"
  done
  zstd -q --zstd=wlog=14 --no-content-size -3 -c "$f" > "$f.w14.zst"
  timeout 120 ../../.lake/build/bin/Vectors unzstd 1100000 \
    < "$f.w14.zst" | cmp - "$f"
done
```

The [indexed replay handoff](IndexedHistory.md) explains the cost
assumptions and remaining allocations. Both dictionary checks in the
[decoder study](ZstdDecoder.md) were repeated after trimming.

## DEFLATE

The complete 11-member set passed for each of three GNU gzip 1.14
levels. The harness removes only the ten-byte timestamp-free gzip
header and eight-byte trailer. The Lean raw reader requires exact
consumption.

```bash
set -euo pipefail
for f in *.bin; do
  for level in 1 6 9; do
    gzip -n -"$level" -c < "$f" > "$f.$level.gz"
    head -c -8 "$f.$level.gz" | tail -c +11 > "$f.$level.raw"
    ../../.lake/build/bin/Vectors inflate 1100000 < "$f.$level.raw" | cmp - "$f"
  done
done
../../.lake/build/bin/Vectors stored < kennedy.xls.bin |
  ../../.lake/build/bin/Vectors inflate 1100000 | cmp - kennedy.xls.bin
```

## zlib and gzip

GNU gzip 1.14 and pigz 2.8 supplied 66 complete-member vectors in
total. All 66 passed. Both external tools also decoded 11 Lean-generated
streams each. The gzip outputs included every optional header flag.
One concatenation of all eleven gzip members returned 2,810,784 bytes.

```bash
set -euo pipefail
for f in *.bin; do
  for level in 1 6 9; do
    ../../.lake/build/bin/Vectors gunzip 1100000 < "$f.$level.gz" | cmp - "$f"
    pigz -z -n -p 1 -"$level" -c < "$f" |
      ../../.lake/build/bin/Vectors unzlib 1100000 | cmp - "$f"
  done
  ../../.lake/build/bin/Vectors zlib < "$f" | pigz -dc | cmp - "$f"
  ../../.lake/build/bin/Vectors gzip-extra < "$f" | gzip -dc | cmp - "$f"
done
cat *.bin > all.can
cat *.bin.6.gz | ../../.lake/build/bin/Vectors gunzip 2810784 | cmp - all.can
```

## Brotli

Brotli CLI 1.2.0 was used only for fixture generation and compatibility
checks. Run in the corpus directory with the pinned members above. Use
the local path to that executable as needed.

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.head *.bin; do
  for q in 0 4 6 11; do
    brotli -q "$q" -c < "$f" > "$f.$q.br"
    timeout 120 "$v" unbr 1100000 < "$f.$q.br" | cmp - "$f"
  done
done
for f in *.bin; do
  "$v" br-store < "$f" | brotli -dc | cmp - "$f"
  "$v" br < "$f" | brotli -dc | cmp - "$f"
done
for n in 1 2 3 4 5 6 7 34 98 258 259 1090 2114 6210 22594 65535 65536 65537 1048576 1048577 16777216; do
  head -c "$n" /dev/zero > run.zeros
  "$v" br-fill 0 "$n" </dev/null | brotli -dc | cmp - run.zeros
done
```

The original decoder passed 20 small fixtures, 44 prefixes with a
2,048-byte output cap, and 40 complete files. All four versions of
kennedy.xls reached the per-file qualification limit. Up to six ran
concurrently. After the [history lifetime change](BrotliStreams.md)
the same 44 complete files passed. Both writers passed all 11 members
in the reverse direction and all 21 singleton lengths passed.

## Shared Brotli

Use the 11 Canterbury prefixes and Brotli CLI 1.2.0. The path below
assumes the tool is on the search path. All 22 large-window streams
passed in each direction. All 11 dictionary-compressed inputs passed
with both the raw dictionary and the equivalent serialized one. The
reference decoder accepted all 11 nonspilling copies and rejected
the 11 spanning copies. The latter reproduced two copies of each
input under the Lean model. See [the reduced witnesses](SharedDictionary.md#reproduction-and-interoperability).

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.head; do
  for w in 25 30; do
    brotli --large_window="$w" -q 6 -c < "$f" | "$v" unbr-large 2048 | cmp - "$f"
    "$v" br-window "$w" < "$f" | brotli -dc | cmp - "$f"
  done
  "$v" br-dictionary < "$f" > "$f.shared"
  "$v" br-normalize-dictionary < "$f.shared" | cmp - "$f.shared"
  brotli -q 9 -D "$f" -c < "$f" > "$f.dict.br"
  "$v" unbr-dict raw "$f" 2048 < "$f.dict.br" | cmp - "$f"
  "$v" unbr-dict serialized "$f.shared" 2048 < "$f.dict.br" | cmp - "$f"
  "$v" br-copy 2048 2048 </dev/null | brotli -dc -D "$f" | cmp - "$f"
  cat "$f" "$f" > "$f.twice"
  "$v" br-copy 2048 4096 </dev/null > "$f.cross.br"
  "$v" unbr-dict serialized "$f.shared" 4096 < "$f.cross.br" | cmp - "$f.twice"
  if brotli -dc -D "$f" < "$f.cross.br" > "$f.cross.out"; then
    cmp "$f.cross.out" "$f.twice"
  else
    echo "reference rejected $f.cross.br"
  fi
done
```

For the two-byte witness, write `AA` without a newline as the raw
dictionary. Use `Vectors br-copy 1 2` and `Vectors br-copy 2 2` on
empty stdin. For the nonempty-history pair use `br-cross-vector` and
`br-cross-control` with dictionaries `xy` and `xyAB` respectively.

## Input identities for the scheduled and compact readers

The [242-file manifest](Data/TransferVectors.sha256) covers the
[allocation study](ReservationEventCorpus.md) and the
[full reader grid](ReservationTransferCorpus.md). It contains 11 full
members, their 11 prefixes, 11 serialized dictionary files, and 209
codec inputs. Only the digest list and results are committed.

On 2026-12-17 the complete members were compared again with the pinned
archive. All 2,048-byte prefixes matched. GNU gzip 1.14, pigz 2.8,
Zstandard 1.5.7 and Brotli CLI 1.2.0 regenerated their respective wires
byte for byte. Raw DEFLATE was extracted from the gzip members. The
wrapped and framed inputs were also decoded externally and compared
with their sources. The Shared Brotli CLI check passed the raw prefix
as its dictionary. The Lean `Vectors` generator reproduced the serialized
dictionary file. The external command does not validate its serialization.

After generating the files above, also save the pigz streams from the
wrapper checks. Run the following from the repository root.

```bash
set -euo pipefail
export LC_ALL=C
(
  cd .research-cache/corpus
  for f in *.bin
  do
    for level in 1 6 9
    do
      pigz -z -n -p 1 -"$level" -c < "$f" > "$f.$level.zz"
    done
  done
  sha256sum --quiet -c ../../Research/Data/TransferVectors.sha256
)
```

A different encoder version may generate another valid wire. Keep that
experiment separate from exact reproduction. The [known crossing
disagreement](SharedDictionary.md#reproduction-and-interoperability)
uses additional controls outside this manifest.

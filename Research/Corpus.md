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

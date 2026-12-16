# Ordinary Brotli interoperability for 420 exact references

[WideVectors](../RCompress/Formats/Brotli/Reference/WideVectors.lean) identifies a valid shared file with empty LZ prefix and no custom tables with the ordinary built-in source. The general singleton proof therefore specializes to the ordinary profile. [LUVectorsStudy](../LUVectorsStudy.lean) exports twenty cases at each base length from four through 24 and checks both Lean entry points as well as an insufficient output budget. [LUVectors](Data/LUVectors.csv) keeps IDs and sizes for every case.

Reproduce the Lean generation and packet checks after a full build. The first command regenerates the fixtures.

```bash
set -eo pipefail
.lake/build/bin/LUVectorsStudy .lake/static-refs | cmp - Research/Data/LUVectors.csv
test "$(find .lake/static-refs -maxdepth 1 -name '*.br' | wc -l)" = 420
for n in 4 10 14 22 24
do
  for i in 0 3 15 16
  do
    f=".lake/static-refs/ref-$n-$i"
    .lake/build/bin/Pipe br 3 37 < "$f.br" | cmp - "$f.bin"
  done
done
```

The independent vector check used the non-Rust Brotli CLI 1.2.0. With that executable on the path, run the following after generation.

```bash
set -eo pipefail
brotli --version
for f in .lake/static-refs/*.br
do
  brotli -dc < "$f" | cmp - "${f%.br}.bin"
done
```

The CLI was used solely to cross-check the ordinary streams. The custom serialized dictionary cases in the next studies use Lean's parser, decoder and packet paths. No external timing or hardware result is inferred.

# Wrapper checks with the alternate DEFLATE length rule

## One boundary, two wrappers

[VariantShell](../RCompress/Formats/Deflate/VariantShell.lean)
separates an opening, a history and window context, the
payload relation, and a content-derived trailer. The reader
consumes a prefix, returns the exact remainder and checks
the output limit. The soundness direction verifies the
full trailer on success. Completeness holds for a valid
payload up to the caller's credit.

- [VariantGzip](../RCompress/Formats/Deflate/VariantGzip.lean)
  keeps the ordinary gzip header parser, including optional
  fields and FHCRC. The initial history is empty. Verify
  the actual CRC32 and output length modulo 2^32.
- [VariantZlib](../RCompress/Formats/Deflate/VariantZlib.lean)
  retains all CMF, FLG and dictionary rules, including
  the advertised window and the big-endian Adler-32
  check. Check DICTID against the full supplied bytes
  before truncating history for replay.
- [VariantMembers](../RCompress/Formats/Deflate/VariantMembers.lean)
  starts each member with a fresh context and shares the
  total credit. A file contains at least one member. The
  input must end exactly at a member boundary. A failed
  later member cannot become an accepted trailing suffix.
  A complete member with zero output is allowed.

The fixed end code costs seven bits in either interpretation.
[VariantMinimum](../RCompress/Cost/VariantMinimum.lean)
proves every block has at least ten bits including its
leading flags. This recovers the 20-byte minimum gzip
member and a safe ⌊input length / 20⌋ fuel bound for
member iteration. The original successes are embedded
with the same credit. The compatibility interface is
for investigating incoming words. The default encoders
and decoders remain independent.

## Tests

Use `lake exe DPermitStudy .lake/dpermit` to regenerate
the [80 mixed-block pairs](Data/DPermit.csv). Flags cycle
through every low-bit combination. The 16 strict cases
are distributed over two books. The other 64
use at least one extra spelling. The tests also check
nonempty suffixes, a three-member file with shared
credit, a one-byte-short limit, extra input, a damaged
member checksum, changed ISIZE and a damaged Adler-32.

For the three additional dictionary cases the very first
token is a copy of length 258 at distance one. The presets
have 1, 256 and 32,769 bytes. Changing byte zero must fail
the dictionary identifier even when that original byte
lies outside the retained history. Missing dictionaries
and insufficient credit fail too.

[All 243 external checks](Data/DPermitCLI.csv) recovered
the specified bytes. GNU gzip 1.14 and pigz 2.8 both
read the gzip members. Pigz also read the bare zlib
wrappers. Python only exposes the stock zlib 1.3.2
decoder for the three preset-vector cross-checks.
No timing comparison is made.

```bash
set -eo pipefail
lake exe DPermitStudy .lake/dpermit | cmp - Research/Data/DPermit.csv
export LC_ALL=C
{
  echo "file,codec,status"
  for f in .lake/dpermit/*.gz .lake/dpermit/*.zz
  do
    if [[ "$f" = *.gz ]]; then list="gzip pigz"; else list="pigz"; fi
    for engine in $list
    do
      if "$engine" -dc < "$f" > .lake/dpermit/output 2> .lake/dpermit/log
      then
        cmp .lake/dpermit/output "${f%.*}.bin"
        result=equal
      else
        result=rejected
      fi
      echo "${f##*/},$engine,$result"
    done
  done
  for f in .lake/dpermit/*.stream
  do
    python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' "${f%.*}.preset" < "$f" | cmp - "${f%.*}.bin"
    echo "${f##*/},zlib,equal"
  done
} | cmp - Research/Data/DPermitCLI.csv
```

These files show a real interoperability distinction.
They do not justify switching the existing profile
after an error or teaching a strict writer to emit
this additional spelling.

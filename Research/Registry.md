# Interpreting the RFC Editor register

The [source manifest](Data/Standards.tsv) and [scoped records](Data/Errata.tsv)
identify the evidence snapshot. A second retrieval of the
[RFC Editor register](https://www.rfc-editor.org/errata.json)
on 2026-12-14 matched the recorded 12,194,805 bytes
and SHA-256 digest. Local verification of all seven RFC
texts also matched the manifest. Status is a property of
that snapshot and can change. Check the current registry
when updating a profile. The [December 17 recheck](SourceReview.md)
found a new global digest and the same 17 complete scoped records.

The five [verified entries](VerifiedErrata.md) have individual
proofs and regression vectors. The following table accounts
for the **remaining twelve**. The explanations are local
model choices. No open or rejected proposal is imported
as an additional normative requirement. The
[reading lemmas](../RCompress/Spec/Interpretations.lean)
cover several of the decisions.

## Reported

| Record | Issue and treatment |
|---|---|
| [1951 EID 7764](https://www.rfc-editor.org/errata/eid7764) | Extra-bit significance. Use the integer packing rule of [§3.1.1](https://www.rfc-editor.org/rfc/rfc1951.html#page-5). In consumption order 0111 gives 14 and 1110 gives 7. See `Review.extra14` and [fixed block vectors](Fixed.md). |
| [1951 EID 8429](https://www.rfc-editor.org/errata/eid8429) | Treat width zero as absence from the distance alphabet. `Review.no_symbol` shows no distance can be read from an all-zero alphabet. See the [tree profiles](Dynamic.md). |
| [7932 EID 6977](https://www.rfc-editor.org/errata/eid6977) | Only an explicit distance requests a distance block symbol, following [§10](https://www.rfc-editor.org/rfc/rfc7932.html#section-10). `Review.implicit_category` proves the category stays unchanged on successful implicit references. The [switch rule](BrotliSwitchRule.md) applies separately to actual switches. |
| [8878 EID 7567](https://www.rfc-editor.org/errata/eid7567) | The two literals headings have similar names. Use section numbers. The [whole section](../RCompress/Formats/Zstd/Literals.lean) contains a [header](../RCompress/Formats/Zstd/LiteralHeader.lean) and data. |
| [8878 EID 8085](https://www.rfc-editor.org/errata/eid8085) | The last repeat example still conflicts with the update prose after correction 6442. The [checked trace](VerifiedErrata.md) preserves the third slot. |
| [8878 EID 8195](https://www.rfc-editor.org/errata/eid8195) | Use weight order, then increasing symbol number on ties. [The two-byte example](../RCompress/Experiments/Weights.lean) decodes 10 0d hex to 0,1,5,4. For 0,1,4,5 use 01 0d. Both full-frame checks appear below. |
| [8878 EID 8668](https://www.rfc-editor.org/errata/eid8668) | A treeless block reuses the available Huffman tree, including a dictionary tree if no later one has been installed. `Review.retain_tree` proves that only a new compressed literal tree replaces it. |

## Held for document update

| Record | Issue and treatment |
|---|---|
| [8878 EID 9223](https://www.rfc-editor.org/errata/eid9223) | Keep private arrangements separate from public registration. On nonzero IDs in the reserved ranges a public caller supplies a registration predicate. Neither successful file lookup nor ID equality proves registration. `Review.registration` and `Review.private_use` check the branch. |
| [8878 EID 9228](https://www.rfc-editor.org/errata/eid9228) | Check the content checksum whenever present. This is a stricter reader policy than ignoring it under [§3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3). The [diagnostic decoder](ZstdDiagnostics.md) distinguishes failure classes. |
| [8878 EID 9266](https://www.rfc-editor.org/errata/eid9266) | Keep the two [repeat-offset policies](DictionaryWriter.md). One requires a positive offset below the full dictionary size. The other requires a positive offset at most the content size. `Review.positive_repeats` excludes zero in both. A parsed offset still faces history checks at use. |
| [8878 EID 9267](https://www.rfc-editor.org/errata/eid9267) | The default rejects a [two-byte zero sequence count](ZstdSequenceCounts.md). An explicit numeric rule permits it only at the exact end of the sequence section. [Normalized series decoding](ZstdNormalization.md) implements both interpretations. |

## Rejected

[8878 EID 9227](https://www.rfc-editor.org/errata/eid9227)
concerns the decoder-side requirement on the reserved
bits of the sequence modes byte. The model accepts only
zero reserved bits according to the wire constraint.
`Review.sequence_reserved` derives this from the grammar.
The rejected proposal is not used to claim a universal
diagnostic requirement on other implementations.

## Independent vectors

Run `lake exe ReadingStudy .lake/readings`. The
[Lean column](Data/Reading.csv) uses the default profiles.
The output length names the candidate reference output
even when the strict reader rejects the word. The
[external column](Data/ReadingCLI.csv) uses gzip 1.14,
pigz 2.8 and Zstandard CLI 1.5.7. All successful CLI
outputs matched the generated bytes. The two worked
Huffman streams, three nonzero reserved mode patterns
and one changed content checksum agree with the chosen
interpretations. Zstandard accepted the two-byte zero
but rejected it with an extra byte after it.

The gzip tests also bracket a **separate** issue outside
the register. The [printed length bands](https://www.rfc-editor.org/rfc/rfc1951.html#page-11)
end symbol 284 at 257 and assign 258 to symbol 285.
Both external readers additionally accepted symbol 284
with extra value 31 as length 258. The [strict grammar](Fixed.md)
rejects this spelling. Keep this compatibility choice
separate from the extra-bit ordering report.

```bash
set -eo pipefail
lake exe ReadingStudy .lake/readings | cmp - Research/Data/Reading.csv
export LC_ALL=C
{
  echo 'file,decoder,result'
  for file in .lake/readings/*.gz .lake/readings/*.zst
  do
    case "$file" in
      *.gz) engines="gzip pigz" ;;
      *.zst) engines="zstd" ;;
    esac
    for engine in $engines
    do
      if "$engine" -dc < "$file" > .lake/readings/out 2> .lake/readings/err
      then
        cmp "${file%.*}.bin" .lake/readings/out
        result=equal
      elif test -s .lake/readings/out
      then
        result=rejected-after-output
      else
        result=rejected
      fi
      echo "${file##*/},$engine,$result"
    done
  done
} | cmp - Research/Data/ReadingCLI.csv
```

These are observations of specific inputs. They establish
neither a normative interpretation nor general agreement
with another decoder. For further independent checks,
see the [standards ledger](Standards.md).

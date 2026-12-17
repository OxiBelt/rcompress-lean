# Standards source recheck

On 2026-12-17 all seven [RFC Editor texts](Data/StandardsRecheck.tsv)
matched the [original manifest](Data/Standards.tsv) byte for byte. The
global [errata register](https://www.rfc-editor.org/errata.json) changed,
but the complete records for these seven documents remained identical.
The scoped index contains **17 records, including five verified corrections**.

| Object | Earlier retrieval | December 17 retrieval |
|---|---:|---:|
| Texts matching all recorded SHA-256 digests | 7 | 7 |
| Global register in bytes | 12,194,805 | 12,234,072 |
| Verified | 5 | 5 |
| Reported | 7 | 7 |
| Held for document update | 4 | 4 |
| Rejected | 1 | 1 |

The two manifests retain the distinct global digests. Selecting the
seven documents, keeping all fields in the returned record order,
sorting object keys and serializing one compact JSON record per line
gave the same SHA-256 on both retrievals.

```text
31571f9745a77dc6845a2531be8501a6c6b5e21e84193dad3a1e46fb6da5bf34
```

The [scoped TSV](Data/Errata.tsv) is ordered differently from the
download. The sorted rows also matched. See the
[verified cases and a residual example conflict](VerifiedErrata.md)
and the [twelve other dispositions](Registry.md). A future change of
status requires a new review.

## Recheck the source records

From the repository root, use a fresh local directory. Inspect any
differences in text, status, affected section and corrected wording
before changing a profile. A new global register digest on its own is
insufficient to identify a change to a codec.

```bash
set -euo pipefail
export LC_ALL=C
mkdir -p .research-cache
d=$(mktemp -d .research-cache/rfc-review.XXXXXXXX)
for i in 1950 1951 1952 7932 8878 9659 9841
do
  curl -fsSL "https://www.rfc-editor.org/rfc/rfc$i.txt" -o "$d/rfc$i.txt"
  curl -fsSL "https://www.rfc-editor.org/rfc/rfc$i.html" -o "$d/rfc$i.html"
done
curl -fsSL https://www.rfc-editor.org/errata.json -o "$d/errata.json"
awk -F '\t' '/^rfc/ { print $3 "  " $1 }' Research/Data/StandardsRecheck.tsv > "$d/texts"
(cd "$d" && sha256sum -c texts && sha256sum errata.json)
jq -cS '.[] | select(."doc-id" | test("^RFC(1950|1951|1952|7932|8878|9659|9841)$"))' \
  "$d/errata.json" | sha256sum
jq -r '["rfc","eid","status","section","type","submitted"],
  (.[] | select(."doc-id" | test("^RFC(1950|1951|1952|7932|8878|9659|9841)$")) |
   [."doc-id",.errata_id,.errata_status_code,.section,.errata_type_code,.submit_date]) |
  @tsv' "$d/errata.json" | sort > "$d/scoped"
sort Research/Data/Errata.tsv | cmp - "$d/scoped"
```

## Check the theorem and clause links

[Evidence.lean](../Evidence.lean) resolves 195 clause entries to 194
distinct Lean theorems. The metadata parser serves both the general
chunk grammar and global metadata. Each entry uses the declared source
range. The generator checks theorem kind, module ownership, source
location and handoff existence. Membership in this curated list is not
a formalization of the English sentence associated with a theorem.

The older HTML editions use page anchors for the nested clauses of
RFCs 1950, 1951 and 1952. The printed section number stays visible in
the table. RFC 8878 uses a separate section anchor for Appendix A.
Every generated target and every Lean line range was checked against
the reviewed files. After the source recheck above, repeat the HTML
check with the same directory.

```bash
lake build RCompress
lake env lean Evidence.lean | cmp - Research/Evidence.md
grep -oE 'rfc[0-9]+\.html#[a-zA-Z0-9.-]+' Research/Evidence.md | sort -u > "$d/anchors"
while IFS='#' read -r page anchor
do
  grep -Fq "id=\"$anchor\"" "$d/$page"
done < "$d/anchors"
```

For each interpretation and its limits see the [coverage ledger](Standards.md).
The external assessment of Shared Brotli end-to-end container compatibility
remains open. Different readings of the flag and different key agreements
are observable even when a file passes every local check under one policy.

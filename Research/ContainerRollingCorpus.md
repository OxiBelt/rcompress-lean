# Test continued delivery with independent Brotli payloads

[ExternalChannels](../RCompress/Formats/Container/Rolling/ExternalChannels.lean) supplies the comparison formulas for a channel linked to the independent parser. Let p be committed bytes, s claimed bytes and u useful history cells at a delivery boundary. Count D=max(0,p−s) bytes still owed. The new representation keeps max(u,D) live bytes. It saves min(s,p−u) against retaining all p committed bytes. It also saves min(u,D) against holding a separate copy of the entire backlog plus u history bytes. Neither comparison charges spare cells or representation overhead.

## Workload and observations

[OEFilesStudy](../OEFilesStudy.lean) uses the [Canterbury files](Corpus.md) and two sets of payloads per member. The ordinary cases use Brotli CLI 1.2.0 at quality six with window exponent ten. The other cases use its quality-nine dictionary-compressed 2,048-byte prefixes. The [additional digest list](Data/ChannelVectors.sha256) covers the eleven small-window compressed files. [The earlier manifest](Data/TransferVectors.sha256) covers all source and shared input identities.

The experiment splits each ordinary payload halfway through the compressed bytes, rounding up, and measures the committed position there. For the dictionary inputs the first piece contains the whole compressed stream and the container carries the dictionary as a hidden resource. Build a first, middle and last data chunk. The first claim pays all committed bytes, all but the history suffix, or none. The middle chunk has empty input and claims half the remaining committed bytes rounded down. The last supplies the rest and requests the remaining output. The scheduled reader uses the minimax policy and 509-byte outer packets. The original full-history container reader receives one packet. Both must export the same archive with no residual credit, and the only visible resource must equal the original source.

| Ordinary first delivery, summed across eleven trials | Full committed prefix | Ring cells | Overflow bytes | Live union |
|---|---:|---:|---:|---:|
| Claim all committed bytes | 1,342,744 | 11,088 | 0 | 11,088 |
| Leave the current window unpaid | 1,342,744 | 11,088 | 0 | 11,088 |
| Defer all output | 1,342,744 | 11,088 | 1,331,656 | 1,342,744 |

On `kennedy.xls` the first 75,206 compressed bytes commit 509,310 output bytes. Claiming all, or leaving only the last 1,008 unpaid, retains 1,008 cells. Claiming none retains 508,302 queued bytes plus the ring. This is the limiting case in which the model cannot discard any committed output. In the shared cases the initial packet terminates the bitstream, so the ring retires and the first two claim policies coincide. Immediate claims leave no backlog. Complete deferral retains 2,048 queued bytes per case.

The [recorded results](Data/ChannelCorpus.csv) contain all three claim settings, including coincident ones. Each ordinary setting sums 2,810,784 transfer reads across complete archives. Complete deferral additionally moved 1,473,099 elements during rear reversals. Each shared setting has 22,528 such reads against a total grant of 45,056 bytes including the hidden raw resources. Counts do not include archive output storage, temporary arrays, the compressed suffix, lists and control records, or instruction costs. The sum across different files describes separate tests.

External tools produced and independently decoded only the compressed payloads. The outer framing and comparison archive are Lean artifacts. This does not establish external interoperability for RFC 9841 §8, and no implicit choice of flag convention or checksum key follows.

## Reproduction

Use the archived inputs identified above and run from the repository root with Brotli CLI 1.2.0 on the search path.

```bash
set -euo pipefail
export LC_ALL=C
d=.research-cache/channel-inputs
mkdir -p "$d"
for f in .research-cache/corpus/*.bin
do
  b=${f##*/}
  brotli -q 6 -w 10 -c < "$f" > "$d/$b.br"
  brotli -dc < "$d/$b.br" | cmp - "$f"
done
(cd "$d" && sha256sum --quiet -c ../../Research/Data/ChannelVectors.sha256)
lake build OEFilesStudy
.lake/build/bin/OEFilesStudy "$d" .research-cache/corpus/*.bin > .research-cache/ChannelCorpus.replay.csv
cmp .research-cache/ChannelCorpus.replay.csv Research/Data/ChannelCorpus.csv
```

The offline controls include legal long stored sequences and a generated dictionary copy with later empty-input deliveries. Reproduce [OEFiles](Data/OEFiles.csv) with `lake exe OEFilesStudy | cmp - Research/Data/OEFiles.csv`.

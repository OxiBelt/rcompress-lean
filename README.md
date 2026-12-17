# rcompress-lean

An independent Lean 4 laboratory for lossless compression.
It contains executable codecs, exhaustive small-instance
oracles, verified transformations and research handoffs for
DEFLATE, zlib, gzip, Zstandard, Brotli and Shared Brotli.

## Start here

- [Results and priorities](Research/Findings.md) compares the oracles, measured opportunities, negative results and the workloads where each matters.
- [Implementation handoff](Research/Handoff.md) gives the encoder recurrences, ring invariants, entry points and regression cases for an independent future port.
- [Standards ledger](Research/Standards.md) separates acceptance rules, optional features, resource limits and unresolved readings. The [theorem index](Research/Evidence.md) links each selected claim to the Lean source lines and its RFC clause.
- [Research guide](Research/Guide.md) indexes the studies and their data. The [journal](Research/Journal.md) records the investigation. The [protocol](Research/Program.md) defines the evidence categories.

## Questions with executable answers

| Question | Finding and boundary |
|---|---|
| Can the cheapest match remove a better decoder plan? | A [fixed DEFLATE witness](Research/DirectMatchWitness.md) changes the best two-issue price from 63 to 74 bits. The [joint Zstandard oracle](Research/ZstdStoredOracle.md) also checks actual section bytes. |
| Should the history scheduler change with the output allowance? | In [176 Brotli workloads](Research/ReservationEventCorpus.md), 131 frontier sets changed. A single successful decode can price all three policies at any sufficient credit with the same packetization. |
| Can a reader skip overwritten history bytes? | [Exact physical equality](Research/ReservationCompactArray.md) and a [sharp write bound](Research/ReservationCompactOptimal.md) justify the change. [Full-file tests](Research/ReservationTransferCorpus.md) locate the narrow cases where it matters. |
| Which LZ matches can an encoder discard? | With ordered distance prices and a stateless continuation, [record-low copy round counts](Research/DistancePruning.md) preserve the full size, rounds and history frontier. Learned prices and repeat state need separate arguments. |
| How should overlapping copies be scheduled? | [Direct and indexed waves](Research/MixedWaves.md) have an exact mixed optimum in an additive model. Both refine scalar replay. |
| How much can a DEFLATE writer optimize jointly? | [Code-length alphabets](Research/JointHeader.md) can be optimized exactly for fixed data books. [Block cuts](Research/BlockCuts.md) are optimal on a specified graph including alignment. |
| Can a wrapper change without decompressing the entire payload? | [Token inspection](Research/Inspect.md) and [history obligations](Research/WrapperTransfer.md) characterize transfers and identify when a preset is essential. |
| Why keep several Zstandard offset histories? | [Five states](Research/RepeatStates.md) suffice for a fixed parse under the stated pricing hypothesis. [Wire repricing](Research/SequenceWire.md) accounts for the actual sequence section. |
| When does a smaller window change meaning? | [Zstandard series](Research/ZstdArchive.md) optimize total bytes and serial peak. [Brotli](Research/BrotliAddresses.md) can move the source into a different dictionary even when a copy is legal at both windows. |
| Does a tight theoretical saving imply a useful optimization? | [Zstandard internal headers](Research/ZstdRewriteSharp.md) admit deliberately redundant families approaching 30% savings under the default rule. The same rewrite saved [zero bytes in 55 existing encodings](Research/ZstdBlockBypass.md). |
| Can an archive reader reject early from untrusted information? | [Shared Brotli directory probes](Research/ContainerHintGuard.md) give a necessary budget condition. On a pass the ordinary complete validation remains mandatory. |

Keep frontiers separate for each workload. All cost comparisons
specify the quantities being minimized. Byte counts, abstract
lane rounds, memory probes and kernel-checked bounds do not
predict native throughput by themselves.

## Scope

The [source recheck](Research/SourceReview.md) covers the seven RFC texts.
The full research target includes
optional features, [verified corrections](Research/VerifiedErrata.md),
[other reports](Research/Registry.md) and the HTTP Zstandard
window profile. Coverage is qualified by the stated relations,
policies and resource limits. In particular review tree and
length interpretations, dictionary and offset rules, the
conflicting container footer clauses, and the explicit hash
key profile. No unconditional interoperability claim follows
from a successful round trip.

## Repository map

| Path | Contents |
|---|---|
| [RCompress](RCompress/) | Independent relations, Lean implementations and proofs |
| [Algorithms](RCompress/Algorithms/) and [Cost](RCompress/Cost/) | Transformations, schedulers, lower bounds and counterexamples |
| [Formats](RCompress/Formats/) and [Pipeline](RCompress/Pipeline/) | Wire grammars, transport, decoders and writers |
| [Checks](Checks/) and [Research/Data](Research/Data/) | Regression cases, recorded results and digests |
| [Vectors.lean](Vectors.lean) and [Pipe.lean](Pipe.lean) | Input and output adapters for interoperability and packet tests |

## Reproduce

Install Elan. From the repository root, run the following commands.

```sh
lake build
lake test
lake exe Survey
lake exe Discovery
lake exe Layouts
lake exe Tiles
lake exe Routes
lake exe Matches
LEAN_NUM_THREADS=2 lake env leanchecker -v --fresh RCompress
```

Use [the workflow](.github/workflows/lean.yml) for the
complete deterministic regression commands. See the
[corpus protocol](Research/Corpus.md) for larger external
vectors. After the build these small examples exercise
the raw, wrapped and packet interfaces.

```bash
set -eo pipefail
v=.lake/build/bin/Vectors
p=.lake/build/bin/Pipe
printf 'abcabcabc' > .lake/sample
"$v" fixed-encode < .lake/sample | "$p" deflate 2 8 9 | cmp - .lake/sample
"$v" gzip < .lake/sample | "$p" gzip 2 9 | cmp - .lake/sample
"$v" zlib < .lake/sample | "$p" zlib 2 9 | cmp - .lake/sample
"$v" zstd-plain < .lake/sample | "$p" zstd 2 9 | cmp - .lake/sample
"$v" br-lz-auto < .lake/sample | "$p" br 2 9 | cmp - .lake/sample
lake env lean Evidence.lean | cmp - Research/Evidence.md
lake env lean --run CheckResearch.lean
```

The toolchain and dependency graph are pinned. Allow network access for the
initial toolchain and dependency downloads. Use `lake clean rcompress-lean`
before building to repeat a clean local qualification. To run the audit
even after a cache hit, run `lake env lean Audit.lean`.

All research modules must be reachable from `RCompress.lean`. The audit
walks that source tree, checks the import closure and rejects transitive
axiom dependencies outside Lean's `propext`, `Classical.choice` and
`Quot.sound`. Its counts include generated declarations. A fresh kernel
replay rechecks the import closure. Neither check establishes that a
proposition accurately expresses an RFC. Read its statement, scope and
independent vectors as well.

## Boundaries

Codecs, proof models, experiments and generators live here in Lean.
[OxiBelt/rcompress](https://github.com/OxiBelt/rcompress) is a read-only
reference for future handoffs. External non-Rust codecs can supply or
cross-check vectors only. No production integration, Rust benchmarking
or hardware performance claims belong in this repository.

Original work is licensed under [Apache-2.0](LICENSE). The extracted RFC 7932 data have a separate [notice and Simplified BSD terms](RCompress/Formats/Brotli/Data/LICENSE).

# Interrupting a validated Brotli copy at an output quota

A [rolling checkpoint](BrotliRolling.md) can still append an entire
meta-block's worth of output to one array before returning. The
[eager raw path](BrotliRaw.md) handles stored-data and metadata cuts.
This experiment introduces a second cut **inside** the delivery of
a checked command. It preserves all stream results and bounds the
nonempty writes sent to a caller. The remaining large literal
insertion case is quantified below.

## Protocol

```bash
lake build Pipe
p=.lake/build/bin/Pipe
$p br 4096 1100000 quota 4096 < input.br > output.bin
$p br-shared 512 1100000 quota 1024 raw prefix.bin < shared.br > output.bin
$p br-shared 512 1100000 quota 1024 serialized custom.dict < shared.br > output.bin
```

The first two numbers give the positive input read size and total
output budget. The quota is positive and independent of both. In
this mode the eager raw path is enabled. Each output write contains
at most the requested quota. EOF and provisional output have the
same contract as the earlier driver. This is a research executable
with no CPU-throughput measurements.

## State and proof map

1. Parse a command, check insert and copy sizes, authorize the
   source, compute the true output charge of a transformed word
   and apply the progress gate before committing. Continue ordinarily
   when the pending output plus this command fits below the quota.
   If it reaches the quota, present a delivery instead.
   [OutputEvent](../RCompress/Pipeline/OutputEvent.lean) proves
   equivalence with the earlier transition under the projection
   that executes the whole command.
2. Stage the initial literals. Drain the bank through that point
   exactly once. The already staged data is the first part of a
   [bundle](../RCompress/Pipeline/OutputBundle.lean). Its tail
   is empty, an actual transformed word, or an immutable periodic
   snapshot for a local or external copy. The snapshot keeps
   references to the needed ring and supplied dictionary. No copy
   expansion is required to construct it.
3. A pull can straddle the two parts. At offset i it yields exactly
   min(quota, size−i) bytes in order. The [materializer](../RCompress/Pipeline/BundleDrain.lean)
   appends these pieces to a caller-owned array for the executable
   reference proof. The command driver sends them directly to an
   output sink.
4. After consuming the bundle, resume through the stored continuation.
   The [bank proof](../RCompress/Pipeline/DeferredBank.lean) uses
   [optimal ring rotation](RingRotation.md) or the suffix fallback
   to leave exactly the required history. Update recent distances
   once. Do not expose later commands while a bundle is outstanding.
   [OutputRequest](../RCompress/Pipeline/OutputRequest.lean) proves
   the resulting logical stage and its entire output agree with
   the immediate commit.
5. [OutputOffer](../RCompress/Pipeline/OutputOffer.lean) executes up
   to the next output or input pause. [OutputProof](../RCompress/Pipeline/OutputProof.lean)
   proves every intermediate bundle reaches the quota and every
   resume strictly decreases the original lexicographic measure.
   [OutputDrive](../RCompress/Pipeline/OutputDrive.lean) proves that
   processing these stops reaches the same checkpoint as the
   uninterrupted full-history pump.
6. At an input pause consume the available raw prefix, or reject
   invalid alignment. Flush any remaining output even when it is
   smaller than the quota. [OutputLink](../RCompress/Pipeline/OutputLink.lean)
   proves equality with whole-stream decoding for every input
   partition, positive quota, extension setting, source environment
   and output limit. This includes malformed streams.

The IO driver implements the same positive-quota loop with ordinary
handles. The theorems describe the transition system and pure sink
semantics. They do not model operating system write failure, copying
by the allocator, flush behavior of downstream consumers or native
instruction costs.

## Exact writes and space

For quota q > 0 the number of writes in one nonempty bundle of size
b is ceil(b/q). For each intermediate bundle b ≥ q, so

    (q+1) ceil(b/q) ≤ 2b.

The bound is attained at b = q+1. A possibly short end-of-input-call
bundle needs an additive q−1, attained at b = 1. Summing over P
input deliveries, T writes and N output bytes yields

    N ≤ qT                   (q+1)T ≤ 2N + P(q−1).

[QuotaWrites](../RCompress/Cost/QuotaWrites.lean) and
[QuotaTotal](../RCompress/Cost/QuotaTotal.lean) count the actual
piece iteration and prove these inequalities for complete successful
streams. Splitting each bundle separately can require more calls
than a global minimum-count batching strategy. It permits immediate
release at input boundaries.

[BrotliSizes](../RCompress/Cost/BrotliSizes.lean) derives the
16,777,216-byte maximum directly from the header reader and
propagates a bound on remaining output. [QuotaSpace](../RCompress/Cost/QuotaSpace.lean)
proves the following facts.

* Every reachable completed input call leaves no pending output
  and retains min(window, delivered) logical ring cells.
* The command loop starts below the quota. An intermediate bundle
  has at least q and fewer than q + 16,777,216 logical bytes. The
  prefix and tail together satisfy this bound.
* A pause before a partial raw cut has fewer than q pending bytes.
  After that cut the last bundle is below q + 16,777,216.

A large logical bundle can be represented by a small periodic
descriptor. Conversely, the current command parser constructs its
literal list before the cut. A 65,536-byte singleton insertion on
a 12-byte wire still retained a 65,536-byte ready array at quota
64, although no write exceeded 64 bytes. The bound excludes
unparsed input, tables, dictionaries, temporary structures and
caller retention. There is no general quota-sized decoder-space
claim.

## Evidence and workload selection

The 3,930 existing partition cases now also exercise quotas from
one to five, compare final results and check the write bounds on
success. All 44 full reference files passed at read size 4,096
and quota 4,096. The 55 prefix files and 18 Shared Brotli history
fixtures passed at quota 17 using the same input sizes as the
earlier driver.

[Quota.csv](Data/Quota.csv) uses the 44 full streams with fixed
input width 4,096. Each output piece is checked against the source
slice. The study checks occupancy after every call. The per-stream
frontier minimizes nonempty writes, maximum write size, largest
ready first array, deferred refresh traffic and input position of
first output. All 132 rows remain nondominated including ties.

| Quota | Output writes | Largest ready array | Largest write | Bytes deferred to periodic reads |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 79,541 | 357 | 256 | 1,292,367 |
| 4,096 | 5,209 | 4,123 | 4,096 | 437,208 |
| 65,536 | 698 | 65,536 | 65,536 | 75,689 |

The refresh column in the CSV charges only the extra suffix or
patch created by a **deferred periodic effect**. It excludes the
normal drain of ready output, caller writes, container metadata,
hashing and all parser work. The ready array excludes the deferred
tail representation. These windows had not filled when copies
were deferred, so their additional refresh traffic equals their
deferred bytes.

[QuotaSamples.csv](Data/QuotaSamples.csv) distinguishes synthetic
conditions. A 1 MiB external copy at quota 4,096 took 256 writes
and no ready first array. Its cold ring used 65,520 regenerated
bytes. With a full ring of size 1,008 and one external byte, a
516,608-byte copy covers exactly 512 periods and needs no refresh
writes. Lengths one below or above it require one write. The
largest stress test delivers 16,777,216 bytes from a 13-byte stream.
At a budget of 16,777,215 the driver rejects before any output.
These synthetic dictionary copies use the
[modeled crossing semantics](BrotliHistory.md) and are subject to
the documented discrepancy with the external CLI.

## Replay

Use the [corpus protocol](Corpus.md) to prepare the ordinary and
raw-dictionary streams. For the extra prefix and history checks in
[BrotliRolling.md](BrotliRolling.md#replay), supply `quota 17`
immediately after the output limit.

```bash
set -euo pipefail
export LC_ALL=C
lake build Pipe QuotaStudy
s=.lake/build/bin/QuotaStudy
p=.lake/build/bin/Pipe
$s --samples | cmp - Research/Data/QuotaSamples.csv
$s --stress .lake/periods
for f in .lake/periods/*.br
do
  $p br-shared 1 16777216 quota 4096 raw .lake/periods/seed.dict < "$f" | cmp - "${f%.br}.bin"
done
if $p br-shared 1 16777215 quota 4096 raw .lake/periods/seed.dict \
    < .lake/periods/period-16777216.br > .lake/denied
then exit 1
else test "$?" -eq 9
fi
test ! -s .lake/denied
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $s "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    for quality in 0 4 6 11
    do
      $p br 4096 1100000 quota 4096 < "$f.$quality.br" | cmp - "$f"
    done
  done
} | cmp - Research/Data/Quota.csv
```

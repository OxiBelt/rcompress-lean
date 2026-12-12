# Handoff · Continued decoding and complete container execution

This layer composes [framing](ContainerWire.md), [layout](ContainerLayout.md),
[dictionary resolution, metadata and resources](ContainerSources.md),
[checksums](Highway.md) and [resumable decoding](BrotliResume.md).
The format source is [RFC 9841 §8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8).

## Observation and profile choices

Return resources in chronological order and retain metadata with its
origin offset. `Archive.visible` omits hidden resources. `extract`
keeps them available for explicit access. Output is a list, preserving
empty resources and boundaries. Names are never opened as paths.

The model uses the earlier explicit convention, padding, prefix order,
serialized single-chunk and checksum-key choices. In addition, the
following details specify what “keep decoder” observes.

* An ordinary or Shared Brotli header begins one compressed channel.
  A continuation requires such an active channel. It preserves window,
  dictionary, books, recent distances, history, pending production,
  bit suffix and cumulative output count. Padding is transparent.
  A directory or footer closes a channel. A raw or fresh compressed
  chunk requires its predecessor to be closed.
* Channel lifetime is independent of resource lifetime. A compressed
  stream may span successive resources. A repeat metadata chunk may
  inherit state only from another repeat. Its internal references must
  also point to earlier repeat content.
* The available input must expose **at least** the cumulative output
  declared at each cut. Keep excess decoded bytes for a subsequent
  request. Empty input and zero-output deliveries are allowed. At final
  closure the exact output count must agree and the decoder must have
  reached a valid end with no surplus bytes.
* A completed bitstream with buffered output can still satisfy a
  continuation that contributes no additional compressed bytes. A
  subsequent nonempty delivery to a terminal, byte-aligned stream
  leaves surplus bits and fails closure. The RFC does not give a
  finer rule for zero-length continuations or an exact input prefetch
  policy. This model uses backpressure at the output interface.

Joining input bytes and partitioning output by the declared sizes alone
would accept impossible early deliveries. Requiring the exact number
of complete commands at every cut would reject usable literal prefixes.
Both alternatives are covered by counterexamples below.

## Derivations and execution

1. `Brotli.Resume.Delivered` is a finite trace to a budget-feasible
   checkpoint. `Settled` excludes any further nontrivial transition
   on the received bits under that credit. `delivered_iff` proves the
   implementation finds exactly that checkpoint.
2. `Cursor.Portion` describes the required interval in an offered
   prefix. `release_iff` avoids copying the whole prefix by slicing
   the committed array and, when necessary, reading just enough of
   the current insertion or raw field. `Portion.slice` proves that a
   successful continuation keeps precisely that interval, including
   when its beginning was already inside the pending instruction.
3. `Channel.Cut` combines a delivery and its output. `advance_iff`
   proves both directions. `Cuts.joined` and `Cuts.stream` prove the
   emitted fragments concatenate to the ordinary bitstream grammar's
   output. No validation pass through the whole-input decoder is used
   to manufacture the result.
4. `Connect` governs new and continued decoders, and `Decode` describes
   a raw or compressed payload. `Transition` pairs this with resource
   and metadata effects. `Run` composes transitions over the located
   chunks. `execute_append` permits splitting the execution pass at any
   chunk boundary. Parsing the outer framing still requires the full
   input in this prototype.
5. `Machine.Final` requires a closed channel, no unfinished resource
   and a consistent repeat series. `extract_iff` and `unpack_iff`
   prove acceptance and rejection against the composed relations.
   The executable returns no archive on a failed check.

## Exact resource accounting

Charge the number of uncompressed bytes of **every** content chunk.
That includes hidden dictionary resources, metadata and repeated
metadata. For raw chunks use the payload length. For a compressed
chunk use its own declared count, including a continuation. Padding,
directory and footer bodies consume file bytes and no output credit.
External dictionary contents and allocation overhead are separate.

`Transition.balance` and `Run.balance` prove exact remaining credit.
`Run.charge` equates the total declared before decoding to the actual
additional materialized content on every success. `preflight` uses
that sum to reject over-budget files before decompression.
`preflight_eq` proves equality with the incremental checks even on
invalid input. This is useful when a directory or complete header list
is already available. A sequential consumer may prefer to omit the
extra scan.

There is a subtlety in increasing credit. If a machine stopped at
an expensive next step, extra credit could change the cut. On a
successful continuation, `Step.affordable` proves that each exposed
step is also the first step of the successful remainder, so it already
fits. `Cursor.reprice` then preserves the same settled checkpoint.
The backwards invariant `Future` witnesses a completion of the active
channel using no more than all remaining declarations. `Run.reprice`
reconstructs the **same transition sequence** with any initial credit
equal to the declared total plus arbitrary slack.

`Encodes` relates the wire word, archive and exact charge independently
of the caller's budget. `exact_credit` states that extraction succeeds
iff a derivation exists and the charge fits. `Encodes.unique` proves
uniqueness of both the result and cost across budgets. `threshold`
gives the exact acceptance boundary for every valid archive.
`Represents.materialized` and `output_limit` bound all resources and
visible bytes. These theorems do not bound peak physical allocation.
The retained output arrays, original chunks, resource histories,
external input, lists of metadata, unresolved grammar words, and
possibly repeated scans remain material.

## Writers

`Store.compact_roundtrip` and `Store.complete_roundtrip` recover one
raw resource under the earlier representability limits. `Channel.single`
and `Store.br_roundtrip` lift any ordinary Brotli stream to the compact
container. `Store.encode` compares raw output with a singleton or
[tiled](BrotliTiles.md) Brotli form on legal uniform inputs. With
v(x) the shortest varint length, a raw body costs 3+n and the
compressed one costs 3+v(n)+payload length. Including the signature,
flags and length field gives 5+v(body)+body, strictly increasing in
body size. This permits a decision without constructing both frames.
`encode_roundtrip` proves losslessness, `encode_le` bounds the result
by the compact writer, and `uniform_size` proves the exact minimum
within this restricted menu.

## Evidence

`lake test` exercises 144 combinations from 12 input cuts, six
declared prefixes and two ways of placing those cuts across resource
boundaries. The [11-byte ABABA stream](BrotliResume.md) permits 0–2
bytes at cut 10. Requiring three fails although the same whole word
is valid. Cut 11 permits all five. The suite also checks hidden
resources, metadata copies, continuations, external hash providers,
serialized dictionaries, a 62-bit window, broken counts, missing
keys and truncations.

The `box-annotated` example has every chunk type, a hidden two-byte
resource, a split visible resource, repeated leading and trailing
fields, a directory, exact footer and a multipart checksum. Its public
fixture key consists of bytes 0 through 31. File size is 244 bytes.
SHA-256 is `28c33460eb7bb09f1c42f09e8024e3e264c1dda80b105a8f07cd034d3eb78cba`.
The charge is 56. The explicit-key reader returns ABABA.
Both the ordinary and preflight paths reject at 55. Only this example
mode supplies the fixture key.

```bash
set -euo pipefail
lake build Vectors
v=.lake/build/bin/Vectors
"$v" box-annotated </dev/null | "$v" unbox-example 56
```

From the [Canterbury workspace](Corpus.md), all 33 complete-file
writer/reader pairs and all 11 doubled dictionary-prefix fixtures
passed the following Lean-only cross-check. The command adapter
returns bytes for exactly one visible resource. Use the archive API
for multiple resources.

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.bin; do
  for mode in box-store box-indexed box-best; do
    "$v" "$mode" < "$f" | timeout 120 "$v" unbox 1100000 | cmp - "$f"
  done
done
for f in *.head; do
  cat "$f" "$f" > "$f.twice"
  "$v" box-repeat 4096 < "$f" | "$v" unbox 6144 | cmp - "$f.twice"
done
```

No external container interoperability is inferred. The
[standards ledger](Standards.md) records open interpretation and
implementation limits separately.

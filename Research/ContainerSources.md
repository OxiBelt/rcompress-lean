# Handoff · Shared dictionaries, resources and repeat metadata

The wire and ordering layers are described in
[framing](ContainerWire.md) and [layout](ContainerLayout.md).
This layer handles the semantic effects of **decoded** chunks and
the inputs to the next decoder. Keep the dependency and output
coordinates distinct. A chunk offset always refers to the original
file. A dictionary reference selects uncompressed content.

## Causality

A `Container.Bank` keeps individual content chunks and completed
resources separately. A resource has the offset of its initial chunk,
the offset of its final chunk, the initial hiding flag and all its
uncompressed bytes. Hidden resources remain addressable. A partially
assembled resource is never included in the whole-resource lookup.

For each reference in [RFC 9841 §8.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2)
use the following disjoint rules.

| Source | Conditions | Returned bytes |
|---|---|---|
| Resource | Address of whole or first part. Final part must also precede the consumer. Repeat metadata cannot use it. | Concatenated content of that resource |
| Chunk | Address of any earlier content. A serialized dictionary cannot come from a partial chunk. A repeat may use only another repeat. | This one chunk's content |
| Hash | Caller lookup succeeds, a key is supplied and the [type-3 checksum](Highway.md) matches | Supplied dictionary bytes |

`At` specifies an address by a list decomposition with no earlier
occurrence. `readRef_iff` proves the search and conditions. On valid
input uniqueness follows from the [offset invariant](ContainerLayout.md).
`Reference.backwards` covers the immediate pointer. `Dependency.descends`
covers **every** fragment of the pointed resource. `Path.shorter`
and `acyclic` exclude cycles in the internal graph. External lookups
are a pure caller-provided set of bytes. They cannot trigger further
container resolution in this model.

The default reads the serialized-dictionary prohibition for single
chunks as applying to partial data, following the preceding conditional
sentence. `Policy.forbidSingleSerialized` permits testing the broader
reading for every individual chunk. The default joins prefixes in
reference order, with the last adjacent to history. The RFC describes
multiple dictionaries without an explicit ordering equation.
`reversePrefixes` exposes the opposite interpretation. Record the
profile with the vectors. Do not change order on a failed parse.

## Materialization

Resolve entries in wire order. Decode a serialized entry as a complete
[Shared Brotli dictionary](SharedDictionary.md), with the large-window
format cap. It supplies the custom tables and, if nonempty, contributes
one prefix. A separate raw reference counts as one prefix even if
empty. Reject more than one table source or more than 15 combined
prefixes **after** expansion. The syntactic count check alone cannot
detect 15 raw prefixes plus an embedded one.

`Assembly.Supplies` pairs every reference with an ingredient and states
the output equations. `get_iff` proves executable equivalence.
`Supplies.good_tables` certifies the selected tables.
`Supplies.restricted` proves the restriction on internal dependencies
of a repeat. `Assembly.size` bounds aggregate materialized prefix
length by 15 times an explicit per-source bound. No standalone
dictionary file is assumed to encode the assembled prefix. The
31/63-bit scalar bounds alone do not ensure a practical allocation.
Account separately for externally supplied storage.

## Resource effects

`Collection.Accepts` separates metadata, whole, first, middle and last
events. `add_iff` and `batch_iff` prove both one-step and batched
evaluation. `process_append` allows arbitrary content-batch boundaries.
`Draft.push_bytes` proves that storing chunks newest-first and
flattening once at the end preserves chronological bytes. Avoid
quadratic incremental copies. Check the optional last-part checksum
over the entire concatenation. `Accepts.new_resource` ties every new
resource to the finishing event and its checksum. The hiding flag comes
from the first part. An unfinished draft prevents final approval.

`Batch.history` relates the bank of individual chunks to the input
sequence. `Batch.volume_bound` bounds completed plus pending resource
bytes by prior volume plus the total decoded bytes, including metadata.
`visible_bound` proves the same inequality for implicitly returned
bytes. These are logical counts. Whole-file decoding retains both
chunks and resources, and an association list lookup can scan all
prior addresses. An indexed implementation must retain the same
completion point, hash check and causality rule.

## Repeat metadata

[Section 8.4.9](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.9)
requires complete coverage or no repetitions. Project original leading
and trailing notes in chronological order, and project repeated notes
in chronological order separately. Exclude global notes. A repeat's
role must match. Interpret field identity by its two-byte code, and
allow arbitrary ordering within a repeated record. Require exact
multiset equality after selecting codes. This preserves duplicate
custom entries including multiplicity. No field payload may change.

`Repeats.Valid` asks whether there exists **one** global selection
function satisfying all paired records. `infer_policy` proves that
using the union of the observed codes works whenever any selection
does. `smallest` proves that every working selection includes those
codes. `check_iff` verifies the list checker, and `all_or_none`
proves cardinality. For example, if two resources have names, copying
only the first name fails even though that field matches exactly.

### Bounded selection

For uppercase codes (a,b), the slot is 26(a−65) + b−65. Slots 676
and 677 encode id and mt. The implementation assigns invalid labels
a disjoint fallback range so that `slot_inj` and `mask_exact` hold
even on unvalidated data. Only the 678 legal positions are reachable
after field validation. Build by OR-ing a one-bit mask for each
observed code. Probe with one bit selection. `width`, `fast_iff`
and `ready_iff` establish the state bound and semantic preservation.

The lower bound `minimum` applies to a fixed-width representation
that must answer every legal field query for every global subset
without rereading records. `witnesses` supplies legal fields for all
678 slots. `example_valid` and `realizes` show every subset can be
present in a valid leading record. Two distinct masks must be
distinguishable by a legal query. The proof injects 2⁶⁷⁸ distinct
response functions into the available codes. Thus 678 bits are both
necessary and sufficient for **this interface**. Byte-aligned storage
takes 85 bytes, or 11 words at 64 bits each. A sparse adaptive
representation may need less space on particular workloads.

The original union-membership test can scan every repeated field for
each original field. Under a fixed word-array model, a mask takes one
insertion per copied field and one probe per original field, plus
initialization. Lean's natural-number operations may touch several
words. Matching field multisets is a separate operation, still
potentially quadratic within one record. The bound on the mask
excludes those payload bytes, notes and matching costs.

## Reproduce

`lake test` runs `Checks/Sources.lean`. Cases include partial-resource
availability, earlier and future pointers, both prefix orders,
serialized dictionary restrictions, repeat-only sources, a verified
hidden multipart resource, wrong bytes and absent hash keys.
All 678 slots were exercised. All 16,384 pairs of subsets of seven
labels agreed between the two checkers and the independent subset
predicate. Incomplete repeat series, wrong roles, inconsistent
omissions and duplicates are retained as rejection tests.

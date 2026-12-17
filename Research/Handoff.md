# Implementation handoff

This is a map from research questions to exact implementations, assumptions and regression cases. The work here is Lean 4 only. A separate port can preserve each result by maintaining the stated conditions. No native speedup, target-specific vector width or machine memory bound is assumed.

Read the [findings](Findings.md) for measured opportunities and the [standards ledger](Standards.md) for parser choices. The [proof index](Evidence.md) links to declarations. The [guide](Guide.md) links to each study's derivation, counterexamples and reproducible controls.

## 1. Select the comparison before implementing

| Workload question | First implementation to inspect | Small independent check |
|---|---|---|
| Can a different match improve replay without losing compressed size? | [Joint search](DirectPackedSearch.md) and [two endpoint comparisons](DirectTwoSamples.md) | [Full Cartesian product](DirectOracle.md) |
| Which direct decoder plan works at a given history limit? | [Whole-token issue pricing](DirectTokenJump.md) and [replay](WaveExecution.md) | [Rewrite and partition enumeration](WaveRebaseOracle.md) |
| Which fixed DEFLATE block fits an issue budget? | [Guarded distance scan](DeflateJointBandSearch.md) and [minimum-byte query](DeflateJointBudget.md) | [Actual wire costs](DeflateJointBytes.md) |
| Which Zstandard parse minimizes section bytes at the same budget? | [Physical price recurrence](ZstdStoredSearch.md) | [Enumerated physical products](ZstdStoredOracle.md) |
| How much live history should a reader materialize? | [Scheduled readers](ReservationEventCorpus.md) and [compact transfers](ReservationTransferCorpus.md) | [Exact small schedules](ReservationOracle.md) and concrete state equality |
| Which preset really determines a zlib output? | [One parse with deferred reconstruction](ZlibPresetProjectedFile.md) | [Run every supplied candidate](ZlibPresetOracle.md) |
| Can a dictionary shrink or a search direction change? | [Shared Brotli window and suffix](BrotliPaired.md), [per-class inverse lookup](BrotliSearchPlan.md) | [Original address search](BrotliSearchOriginalScan.md) and direct address preservation |

Keep one result set per source, input format, parse policy, history allowance, packetization and resource budget. Define which costs the caller constrains and which it minimizes. Retain ties when they carry different future states. Selecting one weighted sum at the start can lose a feasible constrained optimum.

## 2. Share one match representation between encoder and decoder

A token is a literal or a positive backward distance and length. Validate the original source references, preset visibility, length bounds and output credit using the [scalar semantics](Replay.md). The encoder's match graph must contain legal edges with true source equality. A matching hash alone proves nothing about equality. Preserve the index depth in every report.

An **issue** is a group of at most w ordered output operands evaluated from a common history snapshot. At zero-based lane i, distance d uses an external byte at distance d−i if d>i. Otherwise the source is lane i−d. Equality d=i denotes the first lane. A direct issue allows only literals and external addresses. A forwarding stage substitutes each earlier-lane reference using the previous immutable descriptor array. Reading the partially updated array changes the depth model. See the [lane equations](WaveSymbolicLanes.md) and [synchronous doubling proof](WavePointerDoubling.md).

### Direct execution

Use a positive width w. A closed issue has occupancy w and initially the issue count is zero. Offer a literal at capacity w. For a copy with original distance d and length n require d>0 and d≤c, where c is the permitted history. The [whole-copy update](DirectPeriodJump.md) implements the largest permitted whole-period rebasing for this direct model.

```text
D = min(w, d)
K = min(w, d * floor(c / d))
f = max(0, D - occupancy)
if n <= f
    occupancy += n
else
    j = n - f - 1
    issues += 1 + floor(j / K)
    occupancy = 1 + j mod K
```

A literal joins if occupancy is below w. Otherwise it opens one issue at occupancy one. Carry state across adjacent tokens and across an input cut whenever the model permits an issue to span it. Charge a forced flush explicitly. The formula prices a match with a bounded number of arithmetic operations, even for a long self-copy. It assumes a uniform price per direct issue. For forwarding menus use the [mixed recurrence](WaveRecurrence.md) and its [frontier](WaveFrontier.md). The direct dominance argument does not transfer automatically to forwarding.

For T validated tokens the direct price scan uses O(T) abstract arithmetic and two counters. [Searching for the smallest history allowance](DirectPolicy.md) uses at most 1+floor(log₂ w) schedule probes over that scan. Include preflight, integer division, byte movement, token retention and any index space in a separate engineering estimate.

### Encode right to left

At a suffix, P is the number of issues from closed occupancy. R is the largest positive incoming occupancy that saves an issue, or zero if no such occupancy exists. The exact suffix price for 1≤o≤w is P−[o≤R]. Initialize (P,R) to (0,0). For a literal with capacity w follow the [one-operand update](DirectReverseCarry.md). For a match use the same D and K and the [reverse jump](DirectReverseJump.md).

```text
S = min(K, R)
if n == 0
    keep (P, R)
else if n <= S
    keep P
    R = max(0, min(D, R) - n)
else
    j = n - S - 1
    P += 1 + floor(j / K)
    R = max(0, D - (1 + j mod K))
```

1. Build the legal graph for the smaller of the format window and permitted history. Verify candidate equality including overlaps. At partial visit depth, optimality is relative to the resulting graph. Use the [coverage proof](DirectHistoryGraph.md) before claiming all matches were considered.
2. Carry the coding state, accumulated code price, P, R and traceback choice together. Prepending a token can have several offers. Enumerate the admitted offers and apply terminal charges at closure. A state rejected at closure is infeasible.
3. Compare a suffix only against one with equivalent coding state or an explicit simulation proof. Require no higher committed bit charge and no worse issue profile. The exact latter order prefers smaller P, then larger R on a tie. Preserve a complete witness for each surviving choice.
4. To discard a match before suffix lookup, prove equal successor position and a price-preserving coding offer for every admitted suffix state. Use the [two-sample test](DirectTwoSamples.md) for the issue transfer. Testing just closed occupancy gives the wrong order.
5. Serialize a witness and compare its bytes, decoded output, selected issue count and terminal status. Recompute nondominance after byte rounding. A compressed section can still fail its enclosing block's size limit.

The small [product oracle](DirectOracle.md) enumerates parses, code offers, permitted dependency rewrites and issue partitions separately. Retain it as the correctness baseline. Its enumeration can grow exponentially. The [circular search](DirectPackedSearch.md) can avoid retaining obsolete rows, but the number of labels and the traceback cost still depend on the workload.

### Two codec specializations

**Fixed DEFLATE.** Use the [activation scan](DeflateJointActivation.md) when the effective history is at least 2w−2. Sweep lengths downward and activate a distance once at its longest match. For distances below w, keep the largest distance in each equal extra-bit class. For farther distances, keep a representative of the cheapest available class. The [fixed distance alphabet](DeflateJointBandLimit.md) gives at most 14 keys per length before further overlap reduction. At smaller history use the [general filter](DirectSpanFilter.md). The complete search minimizes actual final fixed-block bytes under the selected issue budget. The feasibility test at positive width is source length ≤ budget × w. Check the product for overflow or compare a rounded-up quotient. The theorem does not optimize over all dynamic headers or all block segmentations.

**Zstandard.** The [physical oracle](ZstdStoredOracle.md) fixes the raw or run-length literal writer and the explicit-offset predefined-table sequence writer. Use a source of at most 131,072 bytes and the model's empty starting history. Price the unresolved literal count and entropy transitions with the [right-to-left tariff](ZstdStoredTariff.md). Include the count, mode, initial states, final marker and padding before projecting to actual [section bytes](ZstdStoredPrice.md). Preserve the literal and sequence header transitions until their remaining cost becomes unobservable. The [five-byte key](ZstdPackedPosition.md) is reversible only for eligible positions, shared layout parameters and positive widths through 134. Keep a wider fallback. Do not transfer a stateless dominance test to repeat-offset states, different codebooks or trained literal policies.

## 3. Retain history and deliver output separately

Use the namespace `RCompress.LZ.Reservation`. The [reader strategies](../RCompress/Algorithms/Reservation/HistoryStrategies.lean) choose a schedule for a horizon v. Keep the history ceiling, physical capacity, occupied count and logical delivered length as four different quantities. A dictionary can remain addressable independently of the ring.

### Decide what the allocator is optimizing

The serial model initializes every cell of a new array when replacing an old array. It charges the old and new arrays simultaneously for peak, then drops the old array. Under the factors (2,3,4), at every positive demand i the live cells are at most 2i, transient cells at most 3i and cumulative replacement slots at most 4i. These bounds are for useful demand through v. No reservation is made at zero demand.

| Plan | Construction in ascending order | Proven role |
|---|---|---|
| Terminal | Start at v and repeatedly take floor((v−1)/2) to zero. Reverse the positive terms. | [Least total replacement slots at v](ReservationPrice.md) |
| Minimax | Start from zero. Repeatedly take min(v, 2(x+1)) until v. | [Least maximum excess](ReservationBinaryLoss.md) over the optimum for each possible stopping length |
| Powers | Emit increasing powers of two and clip to v. | [Feasible baseline](ReservationDoubling.md) |

The implementation stores plans in the order required by each helper. `Buffer.init` reverses the descending plan to make the next request available first. Do this ordering change exactly once. A schedule has at most floor(log₂ v)+2 entries with Lean's zero convention. The calculations use unbounded naturals. Avoid evaluating 2(x+1) in a machine word before testing saturation. Under a different allocator, use the [explicit feasibility envelope](ReservationCurve.md) only if its replacement hypotheses hold.

### Execute a batch

Use [batch release](../RCompress/Algorithms/Reservation/DirectWindow.lean), [the compact transfer](../RCompress/Algorithms/Reservation/CompactTransfer.lean) and [the exact array operation](../RCompress/Algorithms/Reservation/CompactLoad.lean). Maintain a chronological source consisting of live ring bytes followed by the current undelivered output. A copy can read its own newly generated prefix. Validate it before omitting any update.

1. Choose a target covering the useful demand after the incoming batch. Consume all intervening controller entries. If growth is required, materialize only the last destination, from the suffix of previous live history and the new bytes. Fill unused cells explicitly. The serial bill can overestimate materialized slots.
2. At stable capacity w, let n be the incoming length. For n≤w use the existing fold. For n>w skip n−w bytes. The cursor after skipping must equal the original write position advanced by n−w modulo w. At w=0 return an empty ring with zero cursor and occupancy. The Lean implementation normalizes one step even for out-of-range stored indices.
3. Fold the surviving bytes from their starting index. Never allocate a temporary suffix merely to save individual writes. No observer may read the ring during the discarded portion. Exact capacity, cells, occupancy and cursor equality license the substitution. The output consumer, checksum and logical count must still receive every byte.
4. Elide a final transfer only when the syntax proves there can be no subsequent history read. Preserve pending output and the unread suffix until their obligations are discharged. A packet end alone supplies no such guarantee.

For growth from x to y cells charge y writes and peak x+y. For a stable update charge min(n,w) writes and peak w. The strict gain is n−w only at final capacity and with n>w. The [single-cell lower bound](ReservationCompactOptimal.md) is worst-case optimal within this model. A different array layout, page replacement, or vector store can have different costs. Keep the [actual packet evidence](ReservationTransferCorpus.md) with any port proposal.

### Format-specific entry points

| Input | Lean entry point under `RCompress` | Required distinction |
|---|---|---|
| Raw DEFLATE | [`LZ.Reservation.Compact.Deflate.parse`](../RCompress/Algorithms/Reservation/CompactInflate.lean) and `inflate` | Preserve the unused byte suffix for a wrapper. Complete inflation requires no trailing bytes. The proof of concept retains parsed tokens. |
| gzip | [`LZ.Reservation.Compact.Deflate.Archive.read` and `decode`](../RCompress/Algorithms/Reservation/CompactWrapper.lean) | Verify each header, FHCRC when present, CRC32 and ISIZE. Start new history per member and carry cumulative output credit. |
| zlib | [`LZ.Reservation.Compact.Deflate.WrappedFile.read` and `decode`](../RCompress/Algorithms/Reservation/CompactWrapper.lean) | Read CINFO and FDICT, check the original preset ID, then retain the correct suffix. Check the output Adler-32 separately. |
| Zstandard | [`LZ.Reservation.Compact.Zstd.decode`](../RCompress/Algorithms/Reservation/CompactFrames.lean) | Restart at each standard frame. Carry tables and repeat offsets between blocks. The prototype materializes a frame list. Keep HTTP policy independent of actual occupancy. |
| Brotli | [`Brotli.Growth.Trim.decode`](../RCompress/Algorithms/Reservation/CompactStreams.lean) and [`Trim.consume`](../RCompress/Algorithms/Reservation/CompactFeed.lean) | Reuse the same cursor and credit across packet cuts. Keep both context bytes. Require legal end fill after the final packet. |
| Shared Brotli | [`Brotli.Growth.Trim.shared`](../RCompress/Algorithms/Reservation/CompactStreams.lean) | Parse and bind supplied dictionary bytes independently. Use the logical window for distance dispatch. Keep the dictionary-size mode distinct from the stream extension flag. |
| Shared container | [`Container.Stream.Extraction.decode`](../RCompress/Formats/Container/PacketExecution.lean) | Supply the complete policy, output allowance and per-chunk encoded cap. Validate structure, resources, channel closure, references, metadata repetition and any required checksums before exporting. |

The table covers decoder alternatives. Each adapter preserves its specified observations. A result of `none` may stand for several causes, including insufficient output credit. An implementation that exposes distinct errors needs the stronger [Zstandard diagnostic model](ZstdDiagnostics.md), [packet semantics](WireReplay.md) or another explicit refinement before reordering checks.

### Continued channels inside a Shared Brotli container

Use [`Container.Rolling.decode`](../RCompress/Formats/Container/Rolling/ScheduledExtraction.lean)
with the same outer policy as `Container.Stream.Extraction.decode`.
The [equivalence](ContainerRollingPackets.md) includes failure, archive
contents and returned credit. Keep the framing parser's maximum encoded
body size separate from the allowance for decoded content.

At an inner delivery, let X be the stream's committed output of length p.
Let s count the bytes already claimed by chunk headers. The caller may
be behind the parser, or ahead of it inside a pending literal insertion.
After each delivery the decoder ring holds u useful bytes. The two-list
queue holds precisely X[s,p−u). Use saturating, clipped intervals.

1. At a new stream, bind the absolute credit to remaining archive credit.
   For each keep operation this remains equal to current remaining credit
   plus the existing channel's claimed count. Check the repeat restriction.
2. Feed the new compressed payload without draining. Record the readable
   origin a, which is preserved across that feed. Predict b, the origin
   after the drain. At terminal syntax b=p. Otherwise b is p minus the
   effective history horizon with saturation.
3. For a request of n bytes, [gather](ContainerRollingPortion.md)
   X[max(s,a),max(b,s+n)) directly from the ring and newly staged bytes.
   Append to the pending queue, pop up to n, then verify any missing
   literal prefix through the target position. Drop any previewed bytes
   already reported. Preserve the zero-count visibility check.
4. Commit only on success. Drain the ring, record s+n and keep the queue
   remainder X[s+n,b). Never discard an outstanding claim on reset.
   Close only when terminal fill is valid and all produced bytes have
   been claimed. Validate resources, repeat metadata and directory before
   exposing the archive.

The [live logical count](ContainerRollingUnion.md) is max(u,p−s).
The [complete accounting theorem](ContainerRollingInvoice.md) bounds
bytes fetched for transfer and bytes rotated out of rear storage by the
decoded debit. Both figures omit decoder work, the independent archive
collection, temporary lists and bit buffering. When the caller defers
all claims, there can still be a full prefix of unreported bytes.
The [continued-file study](ContainerRollingCorpus.md) measures that case.

## 4. Treat dictionaries as part of the contract

**zlib.** A candidate set can contain two different presets that both pass the dictionary ID and final checksum while producing distinct output. Preserve [the 13-byte witness](ZlibPresetShortestConflict.md). Follow the [catalogue dispatcher](ZlibPresetProjectedFile.md) for a resident file. Share a validated parse across candidates. Check enough history, evaluate the trailer predicate and compare the values at the exact history positions touched by the tokens. [Accepted keys identify outputs](ZlibPresetKeyClasses.md). Multiple distinct accepted keys require an ambiguous result. Reconstruct a single output only when the answer is unique. Charge trace construction, candidate screening and final reconstruction separately.

**Zstandard.** For a coordinated private assignment, hold the block bodies fixed. Count actual ID occurrences, filter the available slots by policy and constraints, apply the [allocation optimizer](ZstdAllocationGlobal.md) and construct the receiver's [matching catalogue](ZstdAllocationEndToEnd.md). Reject infeasible assignments. Include dictionary distribution and negotiation in any deployment decision. A shorter emitted frame header cannot authorize reuse of a reserved public ID.

**Shared Brotli.** Preserve dictionary context order and resolved addresses. [Joint window and suffix selection](BrotliPaired.md) characterizes a particular family of edits. Equal legal distances need not name equal data when the window changes. For repeated word queries, reject mismatched affixes and use a [per-class search direction](BrotliSearchPlan.md). With W words and transform-class sizes Tⱼ, the prepared directory bound is Σ min(W,Tⱼ) [logical probes](BrotliSearchProbes.md). Measure construction and key verification separately. For one-off queries the original ascending scan can stop early.

**Containers.** Keep the sender's profile explicit. The local joint report can identify successful readings and share payload work. It cannot tell which interpretation was intended. Never auto-retry with a different policy after malformed input. The [checksum handoff](Highway.md) specifies an explicit key. Nothing in the model authenticates a key or supplies an external dictionary without application input.

## 5. Acceptance checks for a later independent port

* First reproduce the selected Lean witness, assumptions and negative cases. Save the source identity, wire digest, input cuts, configuration, expected bytes or refusal, suffix and relevant resource counts.
* Check active and retired states separately. Include empty packets, a one-byte-short output grant, a match crossing an allocation boundary, a late trailer failure, an oversized field and a valid file that consumes its entire allowance. A streaming sink exposing provisional output needs a documented rollback or error policy.
* Compare control flow and physical state to the scalar or independent reference before comparing counters. For SIMD, keep descriptor reads synchronous, mask invalid lanes, preserve the oldest legal byte, and handle the final partial group. Use the [counterexample collection](Findings.md#regression-cases) to reject tempting shortcuts.
* Compare complete wire sizes for compression. For decoding, distinguish parsing, entropy tables, copies, dictionary setup, checksums, legal input buffering, peak retained cells, first output and failed speculation. Include a baseline with the same acceptance policy and output contract.
* Keep separate frontiers for different corpora and limits. A later hardware study should report cold and warm inputs, architecture and vector features, allocator assumptions, tail behavior and reproducible comparisons. This repository supplies no timing thresholds.

Run the [targeted replay commands](Findings.md#replay-the-results) first. For full qualification follow the [repository procedure](../README.md#reproduce) and the [workflow](../.github/workflows/lean.yml).

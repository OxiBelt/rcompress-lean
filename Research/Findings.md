# Results and priorities

The clearest general result is that **the best choice can change when the caller changes the constraint**. Byte rounding, carry across matches, the output allowance and the treatment of dictionary setup all change decisions. Keep a separate frontier for each workload. Use the [implementation handoff](Handoff.md) to recover the exact assumptions, algorithms and tests.

The evidence below separates theorem statements, bounds in a specified cost model and observed Lean runs. Each recommendation is an engineering judgment. There are no native measurements.

## What deserves a port experiment?

| Situation | Candidate and reason to investigate | What could erase the benefit |
|---|---|---|
| Encoders with an explicit decoder-work budget | [Joint parsing and replay](DirectPackedSearch.md) can preserve decisions lost by isolated match costs. Test fixed DEFLATE and the specified Zstandard section writer first. | Candidate discovery, entropy state, label counts and traceback can dominate. |
| Ordinary and Shared Brotli streams with variable output limits | [Schedule selection from packet observations](ReservationEventCorpus.md) can reuse one accepted run to calculate exact model costs under other sufficient allowances. | A different packetization, allocator or output-size distribution changes the question. |
| Several supplied zlib presets with the same ID | [Single-parse catalogue resolution](ZlibPresetProjectedFile.md) can avoid rebuilding complete candidate outputs and detect ambiguous decoding. | A singleton catalogue can make setup and sparse history analysis unnecessary. |
| Shared Brotli assets provisioned together | [Joint dictionary and window edits](BrotliPaired.md) reduce retained or distributed history in the address-preserving family. | Preserving an existing shared dictionary for many clients can cost less than distributing several edited files. |
| Private Zstandard dictionary catalogues | [Frequency-based assignment](ZstdAllocationGlobal.md) minimizes complete file bytes over the offered IDs with fixed block bodies. | Coordination, out-of-band dictionaries, defaults and public assignment constraints can outweigh the saved headers. |
| Containers with interrupted compressed channels | [Store the union of live history and unpaid output](ContainerRollingUnion.md). This can remove a second copy of much of the decoded prefix. | At full deferral every committed byte can still be owed. The archive resource bank has its own accounting. |
| Already materialized batches larger than a full window | [Skip overwritten puts](ReservationCompactArray.md) only where the [exact trigger](ReservationCompactTrigger.md) is common. | On the tested external files this opportunity was narrow. Zstandard per-block savings are at most one put. |
| Standard Zstandard encodings with minimal internal fields | Keep the [bypass](ZstdBlockBypass.md). All 55 controls already had minimal fields. | Running the complete rewrite unconditionally adds work for these inputs. |

## Verified decisions and their limits

### Encoder and decoder co-design

A direct issue reads from a common snapshot of the previous output. A partially occupied issue can continue into the next token. The pair of numbers in the [backward transfer](DirectReverseCarry.md) gives the exact cost for every incoming occupancy at a fixed positive width. A whole match uses a [constant number of integer operations](DirectReverseJump.md) in that model. An independently defined [product oracle](DirectOracle.md) provides the small-instance control.

* **Fixed DEFLATE.** The [budget query](DeflateJointBudget.md) is minimal over the specified fixed-block grammar with full graph depth. Positive width w and issue budget b admit a solution exactly when the source length is at most bw. The [budget experiment](Data/FBudget.csv) compared 1,620 queries to exhaustive parsing and actual packing. Of these 1,075 were feasible. Increasing the issue allowance between feasible neighboring budgets reduced the minimum byte count 71 times.
* **Zstandard.** The [physical product oracle](ZstdStoredOracle.md) uses actual literal and sequence sections for a fixed encoder profile. Across all binary strings through seven bytes and widths 2, 4 and 8, the [765 queries](Data/ZOracle.csv) covered 188,607 labeled combinations and 777 frontier points summed per workload. Repricing the selected variable-bit witnesses missed an efficient physical price on 162 queries. This observation concerns those witnesses. It does not exclude every possible tied representative.
* **Scope.** These operations do not minimize full files over all block types, dictionary choices or trained entropy tables. A depth cap limits the search domain unless the coverage hypotheses have been checked. Issue and stage counts are abstract objectives. A processor may spend more work constructing the descriptors than it saves on replay.

### History allocation and streaming

For fully initialized replacement arrays, charge held slots, old-plus-new transient slots and cumulative initialized slots. The [uniform rational frontier](ReservationCurve.md) is (A, A+1, A²/(A−1)) for 1<A≤2. This concerns simultaneous bounds at every positive stopping demand across ceilings. Segmented storage or in-place growth changes that model.

Under factors (2,3,4) with prescribed ceiling v, let L=floor(log₂(v+1)). The [least terminal bill](ReservationPrice.md) is 2v+1−popcount(v+1)−L. The [least worst stopping excess](ReservationBinaryLoss.md) relative to the optimum for each stop is v−L. At 32,768 these objectives yield different decisions. The cheapest terminal path costs 65,520 slots. The minimax path costs 98,272 at the endpoint and caps excess at 32,753. The [finite study](ReservationPolicy.md) records both.

For a complete packet already produced, intervening serial allocations can be coalesced into a single destination. The one-pass [Brotli recording theorem](ReservationEventMenus.md) prices these transfers separately from the serial upper bounds. Repricing at a different credit requires successful completion and sufficient new credit. It preserves all input cuts and decoder policies other than the schedule and allowance.

| Canterbury experiment | Result | Interpretation |
|---|---|---|
| [176 Brotli recordings](Data/GrowthCanterbury.csv) | Changing from exact output credit to 1,100,000 bytes changed 131 schedule sets. In 126, the unique choice changed from terminal to minimax. | A permissive allowance and a known output size justify separate comparisons. |
| [1,386 DEFLATE forecasts](Data/TransferCorpus.csv) | Only 36 configurations saved stable writes. All were the same source member, `ptt5`, at 1,024 or 4,096 tokens per group. | Record actual oversize nonterminal deliveries. Larger private buffers can change the latency constraint. |
| [All five families](ReservationTransferCorpus.md) | 209 external-vector decodes returned all 50,616,640 expected bytes counting repeated trials. Eleven of those cases used external Shared Brotli dictionary-compressed prefixes. | This verifies the sampled readers. The outer Shared Brotli container has separate Lean-generated controls. |

The [constructed Brotli family](ReservationCompactGap.md) shows an unbounded additive gap in history writes while held cells stay fixed. The same optimization saved zero writes on all 1,056 external Brotli pricing rows. Neither finding invalidates the other. One is an existence theorem and the other tests prevalence on this corpus.

### Continued Shared Brotli extraction

The new [packet reader](ContainerRollingPackets.md) retains the unread
part of the committed prefix that falls outside the live ring. The
[66 archive trials](ContainerRollingCorpus.md) used independently
encoded compressed payloads inside Lean-generated containers. In
the ordinary small-window cases the 11 midpoint prefixes together
contained 1,342,744 committed bytes. Prompt claims required 11,088
live decoder bytes in total. Leaving just the current window unpaid
had the same result. Deferring all output required 1,342,744 bytes.
These are sums of boundary observations in different files. They
exclude the separate archive bank, metadata, input and temporary
objects. The outer archive comparison is between the Lean readers.

### Dictionaries and wrappers

| Question | Evidence and cost boundary |
|---|---|
| Can a shared parse avoid reconstructing candidate outputs? | The [forced-fallback experiment](ZlibPresetProjectionExternal.md) counted 270,171 candidate output bytes versus 429 projected key bytes and 49,122 bytes of final reconstruction across 52 groups. These quantities exclude trace, checksum and indexing work. |
| Does private reassignment reduce the wire? | Across [20 controlled settings](Data/NJVerify.csv) and 570 assignments, the selected total was 2,710 bytes versus the original 2,914. All selected lengths attained their respective minima. The dictionary delivery cost was excluded. |
| Is a shorter Shared Brotli dictionary always worthwhile? | In the [paired corpus](BrotliPaired.md), charging each dictionary separately reduced their sum from 360,602 to 316,150 bytes. The streams grew from 1,031,747 to 1,031,749 bytes. Use the [client-group model](SharedGroupWriter.md) for a dictionary charged once. |

## Regression cases

Retain these inputs even when a candidate passes large corpus tests.

| Tempting shortcut | Counterexample and required treatment |
|---|---|
| Discard a farther equal-length match with the same isolated cost | At direct width four, `00 01 00 01 00 00 01 00` has [two relevant distances](DirectMatchWitness.md). Keeping only the nearer one changes the two-issue result from 63 to 74 bits, or eight to ten bytes. |
| Explore only weighted optima | Four distance-one operands at width four have [efficient total-stage prices](WaveProfiles.md) (4,0), (3,1), (1,2). The middle point cannot minimize any nonzero nonnegative weighted sum. At a Brotli history ceiling of 2²⁴−16, [two of four allocation points](ReservationUnsupported.md) are also unsupported, including ties. |
| Keep only the low 16 bits of an unfinished gzip header checksum | The [FHCRC state witness](GzipHeaderCRCState.md) distinguishes two states after two further bytes. Two possible endings separated by two bytes can require all 32 bits. |
| Treat an accepted zlib preset ID and output checksum as a unique answer | [Two different three-byte histories](ZlibPresetShortestConflict.md) admit different valid outputs for a 13-byte file. Return an ambiguity result when searching the supplied set. |
| Skip a ring prefix without advancing its cursor | With two cells, the [three-byte example](ReservationCompactArray.md) leaves a rotated array and the wrong cursor. |
| Return success on a Brotli end marker | The byte [`ff`](ReservationGrowPadding.md) has illegal terminal fill. Extra whole bytes also prevent acceptance. |
| Select the Shared Brotli container convention by retrying on error | The [opposite footer rules](ContainerWire.md) require explicit policy. Use [the joint diagnostic](ContainerProfileArchives.md) to report alternatives while enforcing the caller's choice. |

## Replay the results

Use the pinned toolchain and the repository root. These targeted commands reproduce small controls after the corresponding build. They avoid downloading any external corpus.

```bash
set -euo pipefail
lake exe PExistingStudy | cmp - Research/Data/PExisting.csv
lake exe FBudgetStudy | cmp - Research/Data/FBudget.csv
lake exe ZOracleStudy | cmp - Research/Data/ZOracle.csv
lake exe WProfileStudy | cmp - Research/Data/WProfile.csv
lake exe ProjectFeeStudy NDCheck | cmp - Research/Data/NDCheck.csv
lake exe AllocationFileStudy NJVerify | cmp - Research/Data/NJVerify.csv
lake exe GrowthWeightsStudy NVWindow | cmp - Research/Data/NVWindow.csv
lake exe CompactCodecStudy OCSharp | cmp - Research/Data/OCSharp.csv
lake exe OBTrialsStudy | cmp - Research/Data/OBTrials.csv
lake exe ODCorpusStudy | cmp - Research/Data/ODCorpus.csv
lake exe OEFilesStudy | cmp - Research/Data/OEFiles.csv
```

For the larger runs follow [source acquisition](Corpus.md), then the [Brotli recorder](ReservationEventCorpus.md#reproduction), [full reader grid](ReservationTransferCorpus.md#replay) and [continued archive trials](ContainerRollingCorpus.md#reproduction). The [standards recheck](SourceReview.md) and [theorem index](Evidence.md) are independent of those external vectors.

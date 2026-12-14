# rcompress-lean

An independent Lean 4 laboratory for lossless compression. The central
question is which choices can save bits, work, space or streaming delay
while preserving every required observation of the codec.

**Status.** The LZ reference layer proves bounded token replay.
See the [replay handoff](Research/Replay.md) and the [exact parse oracle](Research/Oracle.md).
The [copy and parsing study](Research/DistancePruning.md) covers vector schedules, exact distance pruning and counterexamples.
The [mixed scheduling study](Research/MixedWaves.md) derives an exact two-mode optimizer and its break-even condition.
The [bitstream handoff](Research/Bits.md) covers prefix fields, packing, bounded refill and field fusion.
The [fixed DEFLATE handoff](Research/Fixed.md) includes a single-block optimality proof and gzip cross-checks.
The [Zstandard repeat study](Research/RepeatStates.md) proves an exact five-state optimization for fixed parses.
The [Zstandard framing study](Research/ZstdFrames.md) covers framing syntax, skips and raw/RLE round trips.
The [FSE study](Research/FSE.md) proves transmitted frequency parsing, table construction and indexed inverse lookup.
The [interleaved sequence study](Research/SequenceWire.md) connects five-state optimization to serialized bytes.
The [prefix study](Research/PrefixCodes.md) proves both code orders, exact table planning and a specialization limit.
The [literal-section study](Research/ZstdLiterals.md) verifies Zstandard tree descriptions and one- and four-stream coding.
The [Zstandard decoder](Research/ZstdDecoder.md) composes frames, dictionaries, entropy decoding, history and checksums.
The [indexed replay study](Research/IndexedHistory.md) replaces repeated list traversals and bounds retained block history.
The [dynamic DEFLATE study](Research/Dynamic.md) proves optimal run coding under an explicit codebook menu.
The [DEFLATE stream study](Research/Deflate.md) composes stored and compressed blocks with exact suffix handling.
The [checksum study](Research/Checksums.md) covers adaptive Adler reduction, CRC table construction and four independent lanes.
The [zlib and gzip study](Research/Wrappers.md) covers optional fields, dictionaries, checksums and member concatenation.
The [Brotli prefix study](Research/BrotliCodes.md) covers zero-bit leaves and cumulative run coding.
The [static dictionary and context study](Research/BrotliDictionary.md) proves the exact 12-bit context bound.
The [Brotli command study](Research/BrotliCommands.md) covers length and distance inverses, switching and fused context maps.
The [Brotli replay study](Research/BrotliReplay.md) verifies all copy sources and termination with empty transformed words.
The [Brotli stream study](Research/BrotliStreams.md) verifies multi-block decoding and stored and singleton writers.
The [Brotli tiling study](Research/BrotliTiles.md) proves a 12-period inverse, exact exceptions and a speculative whole-stream decoder.
The [Shared Brotli study](Research/SharedDictionary.md) covers dictionary files, large windows and a cross-decoder discrepancy.
The [split-reference study](Research/SharedSplit.md) derives compatible repeats and exact two-command fusion costs.
The [dictionary routing study](Research/SharedRouting.md) proves indexed context selection, size bounds and per-workload trade-offs.
The [container syntax study](Research/ContainerWire.md) verifies the framing grammar and documents incompatible footer clauses.
The [layout study](Research/ContainerLayout.md) proves resource ordering, directory correspondence, self-sizing footers and exact padding.
The [HighwayHash study](Research/Highway.md) checks the frozen 256-bit profile and verifies speculative streaming updates.
The [resource study](Research/ContainerSources.md) proves dictionary causality, multipart checksums and a minimal repeat-policy mask.
The [resumption study](Research/BrotliResume.md) proves arbitrary byte-split invariance and the stability of partially available output.
The [container execution study](Research/ContainerExecution.md) composes continued decoding, archive extraction and exact credit thresholds.
The [cut study](Research/BrotliCuts.md) synthesizes the earliest legal output split with a bounded checkpoint search.
The [indexed match study](Research/IndexedMatches.md) proves collision-safe candidate coverage and a whole-parse greedy work bound.
The [bounded writer](Research/BoundedWriter.md) proves minimal drains and packed fixed DEFLATE emission at corpus scale.
The [shortest-path study](Research/Shortest.md) certifies suffix prices and exact interval pruning.
The [adaptive index](Research/AdaptiveIndex.md) proves a run-dependent split and reports exact chain counters and workload frontiers.
The [Zstandard grouping study](Research/ZstdGroups.md) proves complete compressed-frame round trips and repeat repricing across block choices.
The [forced-offset study](Research/ForcedOffsets.md) proves three byte-identical implementations and derives when each comparison schedule wins.
The [Zstandard price derivation](Research/ZstdPrices.md) proves a sharp local 25/23 ratio and an explicit whole-frame approximation guarantee.
The [exact sizing study](Research/ZstdQuotient.md) minimizes the predefined cost states and proves byte-identical deferred serialization.
The [FSE gap study](Research/FSEGap.md) proves an exact continuation bound and a tight three-label pruning rule.
The [exact entropy parser](Research/ZstdExact.md) minimizes sequence bits and bounds the residual header cost against the wire oracle.
The [staged match study](Research/ZstdStaging.md) proves how to share pricing across literal counts with at most four pending records.
The [length-limited coding study](Research/PackageMerge.md) proves weighted optimality and reconstructs complete canonical widths from packed merge decisions.
The [dynamic block study](Research/DynamicBooks.md) trains optimal sparse payload trees and selects complete DEFLATE, gzip and zlib streams.
The [header run study](Research/HeaderRuns.md) preserves every menu minimum while reducing the command catalogue.
The [joint header study](Research/JointHeader.md) proves the minimum over all complete code-length alphabets for a fixed pair of data books.
The [zero-run study](Research/ZeroGrid.md) reduces that search to short-command tables with four cost terms per run.
The [refitting study](Research/HeaderRefit.md) proves descent and compares alternative seeds with the complete-tree oracle.
The [data repricing study](Research/Reprice.md) optimizes supported paths under arbitrary learned fees and compares full streams with a joint body oracle.
The [price ordering study](Research/PriceOrder.md) defers match verification and skips sorting certified prefixes with identical output.
The [range-minimum study](Research/RangeMinima.md) preserves full path tables with bounded aligned groups and exact query costs.
The [on-demand study](Research/DemandMinima.md) proves a one-sided cache-hit test, a fill bound and a comparison threshold.
The [DEFLATE cut optimizer](Research/BlockCuts.md) minimizes the absolute end position on a finite grid while carrying history across blocks.
The [shared suffix study](Research/SharedSuffix.md) proves equal bytes with one input index and one shared fixed pass per end cut.
The [rolling history study](Research/RollingHistory.md) proves deferred ring updates, a single copy-source switch and packet invariance.
The [refill optimizer](Research/Refills.md) proves minimum calls, bounded read-ahead and exact suffixes in a 64-bit model.
The [DEFLATE state machine](Research/DeflateMachine.md) covers all block types and proves tight dynamic-header limits.
The [fused wire decoder](Research/WireReplay.md) preserves first failures across chunks and proves a sharp 1,032-byte output bound per incoming byte.
The [wrapper header study](Research/HeaderScans.md) checks bounded gzip metadata skipping, 57-bit checkpoints and zlib preset negotiation.
The [zlib opening study](Research/ZlibMinimum.md) proves minimum state counts and verifies five equivalent FCHECK tests.
The [streaming wrappers](Research/StreamingWrappers.md) preserve integrity, suffixes and cumulative gzip member budgets across packets.
The [six-table Zstandard weight encoder](Research/WeightBank.md) achieves a tight 108-byte worst case among complete positive accuracy-five dyadic tables.
[Trained literal sections](Research/LiteralTrees.md) integrate tree reuse with arbitrary block-local Zstandard parsers and bound local wire regret.
The [exchange study](Research/TreeExchange.md) reduces up to 759 moves to 30 slots, then finds a two-block reversal.
[Optimal tree scheduling](Research/TreeSchedule.md) prices future reuse and verifies the chosen plan against complete legal schedules.
[Bounded suffix queries](Research/SuffixCeilings.md) preserve those frame bytes and certify a cache choice with no excess hold-price calls.
The [forward literal writer](Research/ForwardLiterals.md) verifies descending output, eight-bit numerals and four independent lanes.
[Packed literal tables](Research/PackedNumerals.md) classify all 1,269 reachable fields and prove tight coding bounds.
The [sparse FSE optimizer](Research/SparseFSE.md) minimizes serialized Huffman weights over two accuracy levels and gives a one-byte approximation.
[Phase dominance](Research/PhaseFrontier.md) prunes that exact search without changing frame sizes.
[Three-source replay](Research/ZstdSources.md) handles dictionary crossings, proves exact sequence-history sufficiency and verifies bulk ring commits.
[Byte-driven events](Research/ByteDriver.md) preserve arbitrary packet cuts and establish the minimum skippable-frame countdown state.
[Incremental Zstandard](Research/ZstdStream.md) proves packet and pull equivalence, bounded release and the exact expansion envelope.
[Brotli width runs](Research/BrotliRuns.md) gives an exact one-comparison price rule, a seven-bit greedy bound and a minimum 28-bit flat byte code.
[Minimum Brotli prefix headers](Research/BrotliBooks.md) jointly optimizes repeat spelling, auxiliary code lengths, skips and simple syntax.
[Shared auxiliary tables](Research/BrotliFactors.md) reduces the exact prefix search and prices wire size against width-decoder work.
[Collapsed width decoding](Research/BrotliCollapse.md) eliminates singleton command loops and replaces the implied trie with a fixed field.
[Large-window distance limits](Research/BrotliCutoff.md) fuses symbol validation with book parsing and defines the optional narrower decoder profile.
[Flat Brotli literals](Research/BrotliFlat.md) derives every flat header minimum and verifies a general final-insertion writer with bounded bit packing.
[Brotli literal training](Research/BrotliTraining.md) proves payload optimality, prices depth alternatives and supplies an exact header-plus-payload oracle.
[Unused Brotli leaves](Research/BrotliHoles.md) proves a real byte book must activate an unobserved symbol and studies bounded support extension.
[Header price bounds](Research/BrotliDual.md) uses a verified Kraft relaxation to skip searches while preserving every selected byte.
[Indexed Brotli encoding](Research/BrotliPhrases.md) verifies arbitrary local LZ parses, three trained books, all ordinary distance settings and bounded packet emission.
[Brotli recent-distance scheduling](Research/BrotliRecent.md) proves an eight-history bound, 24 reachable subsets and six spellings per real copy.
[Optimal fixed-book schedules](Research/BrotliSchedule.md) gives an exact recent-distance optimizer, a byte-level counterexample to greedy selection and monotone repricing.
[Early packet release](Research/BrotliRegions.md) proves safe history boundaries, sharp dispatch bounds and a family forcing late decisions on actual Brotli wires.
[Repeated-distance runs](Research/BrotliBursts.md) shares four costs across eight starting histories and proves a sharp five-copy threshold for candidate queries.
[Six ticket comparisons](Research/BrotliTickets.md) proves a sharp decision bound, a shared four-or-five-symbol table and a three-copy threshold.
[Growing Brotli history](Research/BrotliHistory.md) covers arbitrary copy pulls, a tight eviction lower bound and the complete capacity versus call-count frontier.
[Optimal ring rotation](Research/RingRotation.md) derives the minimum data-independent writes after any local or external copy and checks actual cyclic arrays.
[Rolling Brotli decoding](Research/BrotliRolling.md) verifies every input partition with growing history, previews and byte-cut lower bounds for ordinary streams.
[Eager Brotli payload delivery](Research/BrotliRaw.md) proves safe byte cuts for raw and metadata blocks, avoiding quadratic input retries.
[Brotli output quotas](Research/BrotliQuota.md) defers validated copies, proves the write limit and bounds output fragmentation over arbitrary input partitions.
[Interruptible Brotli insertions](Research/BrotliLiterals.md) carries literal contexts through every pause and caps the ready output array at the chosen quota.
[Sharp Brotli header limits](Research/BrotliHeaderLimit.md) proves maximum bit consumption for three profiles and constructs complete streams that attain each bound.
[Bounded pending input](Research/BrotliInput.md) proves when a paused Brotli decoder can reject all futures and reaches the final bit of the largest headers.
[Staged Brotli coding headers](Research/BrotliStaged.md) proves a strict saving in aggregate retained input for sufficiently deep cuts and limits tree-sized retries.
[Adaptive field cuts](Research/BrotliFields.md) bounds stalled coding input to 23 bits and proves how to minimize a dispatch bound under a chosen read limit.
[Brotli header continuations](Research/BrotliCheckpoints.md) integrates field cuts into the full decoder, with at most 222 unread bits at the 24-bit setting and a proved retry budget.
[Standards and errata audit](Research/VerifiedErrata.md) checks all five verified records, proves a sharp Brotli repetition threshold and derives the HTTP window gate.
[Zstandard offset alphabets](Research/OffsetSpan.md) lifts the code-31 restriction, proves a sharp description bound and attains the maximum in a complete stream.
[Compact FSE construction](Research/LiveTables.md) removes dense zero positions and replaces per-state normalization by a proved endpoint recurrence.
[Packed FSE reads](Research/PackedCounts.md) keeps untouched suffixes in byte form and proves when four continuation groups can be consumed with one byte test.
[Zstandard zero-run scheduling](Research/RunScheduling.md) proves exact offline and deterministic online bounds and eliminates repeated failed byte probes.
[Typed Zstandard diagnostics](Research/ZstdDiagnostics.md) preserves output, rejected inputs and the first fault under arbitrary packetization.
[Formatted Zstandard dictionaries](Research/DictionaryWriter.md) proves serialization, a size-coupling counterexample and the six-byte minimum for Huffman trees with at least 255 positions.
[Dictionary-backed frames](Research/DictionaryFrames.md) reuse all sequence tables and certify periodic regeneration.
[Periodic hashing](Research/PeriodicHash.md) proves the complete word-cache frontier and checksummed command equivalence.
[Symbolic CRC updates](Research/CRCCopy.md) replace a whole backward reference by three prefix states and one coefficient application.
[Reversible coefficient checkpoints](Research/CRCCheckpoints.md) minimize stored words under an XOR budget.
[Transposed CRC tables](Research/CRCLayout.md) remove the residue index and prove a byte-budget selector.
[Adler-32 copy updates](Research/AdlerCopy.md) prove bounded arithmetic, prefix removal and zlib preset emission.
[Adaptive prefix probes](Research/PrefixProbes.md) establish tight information bounds for two legal copies.
[Endpoint recovery](Research/EndpointRecovery.md) proves the sharp CRC and Adler widths, table schedules and probe trade-offs.
[Sparse checksum planning](Research/ChecksumDemand.md) derives the least dependency set and an exact dense family.
[Compressed-domain execution](Research/ChecksumExecution.md) proves circular storage, preset removal and joint CRC/Adler evaluation.
[Checksum ring conflicts](Research/ChecksumHazards.md) proves exact capacity thresholds and deferred commits.
[Ascending checksum cuts](Research/ChecksumOrder.md) protect a small ring with one saved value and prove exact read savings.
[Compressed input inspection](Research/Inspect.md) proves raw and wrapper summary equivalence and exact payload preservation.
[Minimum parse history](Research/HistoryCredit.md) proves exact resource summaries and an optimal sparse representation.
[Wrapper transfer](Research/WrapperTransfer.md) preserves exact raw payloads and chooses the minimum zlib window.
[Zlib dictionary rebinding](Research/ZlibRebind.md) reconstructs a valid preset from a separate sparse value list.
[Dictionary identifier information](Research/AdlerOmissions.md) proves a sharp three-byte bound and all minimum-span placements.
[Shared selection](Research/SparseOmission.md) uses the parse to choose dictionary omissions without transmitting positions.
[Dictionary removal](Research/PresetRemoval.md) translates genuinely preset-dependent zlib to gzip with sharp growth bounds.
[Minimum prefix replacement](Research/PrefixRefresh.md) retains the longest reusable suffix and bounds regeneration by 33025 bytes.
[Pricing a common suffix](Research/Sharing.md) proves byte-identical deferred selection and exact token contributions.
[Raw DEFLATE joins](Research/Splice.md) proves the exact byte saving and an optimal field packing schedule across block boundaries.
[Shortest dynamic blocks](Research/DynamicMinimum.md) proves sharp 58-bit and 90-bit minima and all minimizing header and terminator prices.
[Small parse cutoffs](Research/FixedCutoffs.md) proves when fixed beats or ties every dynamic alternative on the same tokens.
[Minimal training guard](Research/GuardClasses.md) proves the exact 746-state summary for future queries at all bit positions.
[Phase-independent rows](Research/PassRows.md) factors the guard into 116 proved-minimal count rows and a phase, with a 464-byte logical word table.
[Fixed starting position](Research/KnownPhase.md) proves the 609-state minimum separately at every phase and realizes it as a decision table.
[Alignment fillers](Research/Alignment.md) minimizes alignment under any block cap and reduces arbitrary schedules to three local choices.
[Joining schedules](Research/JoinSchedule.md) computes exact byte, shift and insertion frontiers with polynomial state bounds.
[Constrained dynamic fillers](Research/DynamicFillers.md) realizes all 128 combinations of opening bits and alignment in two inserts.
[Padding reuse](Research/PaddingReuse.md) classifies all 255 phase and tail combinations and minimizes compatible aligned joins.
[Byte edit certificates](Research/ByteEdit.md) proves exactly one or two changed left bytes and emits a checked range descriptor.
[Reusable member parsing](Research/MemberCursor.md) checks entire gzip sequences and eliminates repeated suffix bit conversion.
[Gzip series conversion](Research/Meld.md) proves exact reassembly, minimum windows and sharp wrapper savings at every frontier point.
[Marginal edit values](Research/EditBenefits.md) prices an optional second change with eight three-bit answers and a 32-byte table.
[Budget allocation](Research/EditThreshold.md) proves the optimal tie mask, complete benefit curve and sufficiency and necessity of six counts.
[Capped edit summaries](Research/Saturated.md) characterizes all future price queries and the earliest saturation test.
[Minimum curve storage](Research/CurveRank.md) proves the binomial state count, exact rank and inverse, and checked intermediate products.
[Global source edits](Research/MemberAllocation.md) realizes the complete aligned prefix frontier with retained source ranges.
[Aligned gzip conversion](Research/AlignedFile.md) closes the edit frontier into complete minimum-size gzip and zlib outputs under both budgets.
[Zstandard sequence budgets](Research/ZstdNeed.md) inverts both window readings and finds the shortest sufficient dictionary suffix.
[Zstandard block projection](Research/ZstdProjection.md) skips literal decoding on validated material and proves the exact body floors.
[Zstandard size inspection](Research/ZstdInspect.md) validates arbitrary input and skips match replay on checksum-free frames.
[Canonical threshold rows](Research/ZstdThreshold.md) proves the 56-bit independent field minimum and exact SIMD width decisions.
[Width-only literal validation](Research/ZstdWidth.md) preserves exact stream acceptance without generating literal symbols for unchecked frames.
[Exact boundary languages](Research/ZstdClasses.md) proves the joint minima of 36 bits for all books and 32 for direct nibbles.
[Indexed completion counts](Research/ZstdIndexedCounts.md) executes full-size joint keys with a proved lookup bound and storage crossover.
[Reachable count intervals](Research/ZstdCountSlices.md) removes empty budgets and evaluates the last two rank levels arithmetically.
[Direct count construction](Research/ZstdBuildCounts.md) builds the small layout from its own earlier writes and proves exact query totals.
[Variable count widths](Research/ZstdNarrowCounts.md) packs each band at its minimum stride and verifies unaligned reads.
[Flat book keys](Research/ZstdFlatCounts.md) implements the byte directory and restores the exact validation engine.
[Packed count bounds](Research/ZstdCountBounds.md) certifies successful construction, both byte totals and the sharp five-byte payload limit.
[Active Huffman alphabets](Research/ZstdActiveKeys.md) finds the sharp 138-leaf ceiling for fixed 32-bit validation keys.
[Mixed validation keys](Research/ZstdMixedKeys.md) solves the prefix capacity problem and compares four layouts per workload.
[Window descriptor inversion](Research/ZstdGrid.md) proves exact rounding, HTTP feasibility and the nine-test tree bound.
[Zstandard header frontiers](Research/ZstdHeaderMenu.md) solves the byte and window problem for every permitted subset of header forms.
[Frame retargeting](Research/ZstdRetarget.md) emits exact frontier headers over an intact body and trailer with a checked and a trusted route.
[Fused validation and planning](Research/ZstdCapture.md) captures exact window demand during rolling replay and incremental hashing.
[Checksum-guided dispatch](Research/ZstdDispatch.md) avoids replay when width validation suffices, with exact plan equivalence.
[Brotli block type compliance](Research/BrotliSwitchRule.md) rejects consecutive equal types and proves a safe early test for one-shot parsing.
[HTTP window migration](Research/ZstdHTTPMigration.md) proves exact header-only feasibility and records a dictionary boundary interoperability difference.
[Serial peak scheduling](Research/SeriesPeak.md) proves a general frontier selector, a two-cap specialization and a counterexample.
[Zstandard series frontiers](Research/ZstdSeriesBills.md) proves the optional-size two-cap rule and guards its use with per-frame policy.
[Zstandard series collection](Research/ZstdCollector.md) validates concatenated frames once per frame and preserves skippable wire ranges.
[Complete archive emission](Research/ZstdArchive.md) constructs every efficient point and preserves all skippable and block ranges.
[Marginal window savings](Research/SeriesSweep.md) computes exact two-choice frontiers with a proved comparison bound.
[Zstandard byte steps](Research/ZstdSavings.md) classifies local savings and combines the two-cap method with the exact sweep.
[Extremal Zstandard series](Research/ZstdRising.md) constructs actual files attaining the n+1 frontier bound through the HTTP cap.
[Zstandard count normalization](Research/ZstdSequenceCounts.md) proves a two-byte shortest rewrite and isolates the numeric-zero interpretation.
[Shortest literal headers](Research/ZstdLiteralAliases.md) preserves the packed extent and bounds savings by two bytes.
[Optimal block field rewrites](Research/ZstdBlockPatch.md) preserves all decoder tracks and failures with up to three bytes saved.
[Full-series field normalization](Research/ZstdNormalization.md) preserves decoding, including rejection, without decompressing during rewriting.
[Fractional limits for field normalization](Research/ZstdRewriteLimits.md) bounds savings per series under both count rules.
[Sharp Zstandard rewrite limits](Research/ZstdRewriteSharp.md) realizes the limiting fractions with complete frames and explicit formulas.
[Seven-byte savings detector](Research/ZstdBlockBypass.md) proves a byte-identical bypass and finds no savings on 55 existing files.
[Forecast probe lower bounds](Research/ZstdForecastLower.md) proves seven reads can be necessary even for a binary answer.
[Optimal six-byte reuse decision](Research/ZstdSixQueries.md) proves the savings and the need for a certified cut.
[Brotli address preservation](Research/BrotliAddresses.md) characterizes every safe window change for a fixed reference trace.
[Brotli window query states](Research/BrotliWindowClasses.md) proves exact class counts, merge equivalence and earliest saturation.
[Brotli command tracing](Research/BrotliCommandTrace.md) recovers the exact address bound during ordinary decoding without storing a trace.
[First alignment repair](Research/FirstAlignment.md) proves exact prefix costs and independent two-byte source lanes for header substitution.
[Brotli stream substitution](Research/BrotliRephase.md) composes address preservation and one alignment repair across all meta-block forms.
[Brotli profile extraction](Research/BrotliScan.md) proves exact admission and byte-preserving minimum-window rewriting from arbitrary input.
[Brotli header choices](Research/BrotliWindowFront.md) proves the four-point frontier over declaration, wire size and prefix writes.
[Brotli distance-book transport](Research/BookPort.md) proves the exact intersection, reverse edit and sharp eight-bit charge.
[Cross-mode Brotli headers](Research/BrotliControlBridge.md) proves a sharp 2,048-bit coding-header change with an interoperable stream.
[Brotli meta-block transport](Research/BrotliModeRows.md) connects address stability, control edits and exact padding at every boundary.
[Reversible Brotli streams](Research/BrotliModeStream.md) proves byte-exact conversion back across modes and admissible windows.
[Phase and size effects](Research/BrotliModePrice.md) proves the linear and balanced price algorithms and a sharp bound for every block count.
[Price classes for legal streams](Research/BrotliModeRank.md) counts every realizable WBITS size pattern and supplies a dense numbering.
[Cross-mode window selection](Research/BrotliModeMenu.md) proves a two-entry size and declaration frontier with a sharp one-byte tradeoff.
[Shared suffix and window constraints](Research/BrotliSourceBudget.md) proves a compact 188-bit admission summary and minimum suffix lookup.
[Window and dictionary frontier](Research/BrotliTrade.md) derives the exact contiguous interval and a conservation law.
[Preserving Shared Brotli copies](Research/BrotliKeepSuffix.md) proves suffix execution, file patching and complete paired decoding.
[Tracing without a site list](Research/BrotliObserve.md) proves an arbitrary fold over decoded references and extracts the exact suffix constraints.
[Paired Shared Brotli edits](Research/BrotliPaired.md) selects and writes optimal suffix and window changes for validated file pairs.
[Sharpness on full Shared Brotli files](Research/BrotliTradeSharp.md) constructs programs requiring all 15 ordinary or 53 extended points.
[Exact shared dictionary cuts](Research/SharedGaps.md) proves disjoint positive window gaps and a six-bit intersection state.
[Inverse suffix selection](Research/SharedCutTest.md) tests a prescribed cut and recovers its minimum window.
[Shared dictionary groups](Research/SharedIntersection.md) proves a composable cut test and a closed form for the maximum common cut.
[Minimum shared-cut storage](Research/SharedGroupWidth.md) proves the 62-bit final and 68-bit extensible state bounds.
[Concurrent and sequential groups](Research/SharedGroupPrices.md) proves distinct exact frontiers and identifies the only peak plateau.
[One dictionary for multiple streams](Research/SharedGroupWriter.md) validates and emits full file groups in order with individual credits.
[Complete-file group witnesses](Research/SharedGroupWitness.md) realizes conflicting client cuts and schedule-dependent selection.
[A 68-bit lower bound on actual files](Research/SharedWireMinimum.md) proves optimal retained state before a second stream arrives.
[Reverse recovery of an ordinary length](Research/BackwardLength.md) proves the known positive-digit rule and an eight-byte promised-input shortcut.
[Reading the last 28 bytes](Research/ContainerFooterIndex.md) proves exact recognition and uniqueness of a final footer chunk.
[The minimum suffix for footer access](Research/ContainerFooterMinimum.md) proves sharp bounds of 27 and 28 with complete file witnesses.
[Direct directory access](Research/ContainerDirectoryJump.md) verifies an indexed seek with bounded non-directory input.
[Content spans from copied headers](Research/ContainerListing.md) proves ordered interval and output-charge equivalence.
[Directory-based early rejection](Research/ContainerGuard.md) safely applies a promised-input shortcut on the rejection path of an untrusted file.
[The 617-byte directory bound](Research/ContainerEntryLimits.md) derives the sharp interval for entries with usable header copies.
[Bounded directory probes](Research/ContainerEntryProbes.md) verifies three reading strategies and quantifies the cost of duplicated input.
[Directory scan stopping rule](Research/ContainerDebit.md) proves the exact visited prefix and remaining credit.
[Bounded directory preflight](Research/ContainerIndexGuard.md) proves equivalence of the early prefix scan on complete archives.
[A 38-byte charge probe](Research/ContainerChargePrefix.md) skips dictionary references and checksums on the budget path.
[A charge-only archive guard](Research/ContainerHintGuard.md) proves full extraction equivalence and measures the cost of weaker early rejection.
[Minimal directory charge prefixes](Research/ContainerChargeMinimum.md) proves the 38-byte general and 27-byte raw-only thresholds.
[Reusing surplus sample bytes](Research/ContainerChargeCache.md) proves no repeated input charge and exact successful scan volume.

See the [standards ledger](Research/Standards.md)
for the exact scope and [journal](Research/Journal.md) for reproducible
results. The [program](Research/Program.md) explains the research method
and how to resume it.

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

# Standards coverage and interpretation ledger

The research target is complete coverage of the base codecs,
their optional features and the selected extensions. This ledger
points to evidence at the level of each implemented clause family.
The [theorem index](Evidence.md) links selected results to their
defining modules. The [topic guide](Guide.md) collects the longer
proof chains and reproducibility notes.

Read a check as a statement about its Lean relation and hypotheses.
The relation's correspondence to prose, the extraction of tables
and the choice between incompatible readings still need review.
No count of passing tests or high-level theorems establishes
unconditional conformance. Review packet boundaries and diagnostic
requirements separately from one-shot acceptance.

The [December 17 source recheck](SourceReview.md) covers the seven
texts and all 17 relevant errata records. The sections below distinguish
the original readers, their refinements and optional experiments. For a
shorter implementation path start with the [handoff](Handoff.md).

## What to use

| Interface | Acceptance and writer scope | Review before porting |
|---|---|---|
| Raw DEFLATE | Stored, fixed, dynamic and mixed streams, bit and byte cursors, trained and partitioned writers | State the tree policy and output limit. The ordinary band reader uses 285 for length 258. Reserved distance symbols cannot occur in a copy even when the header transmits 32 widths. |
| zlib | All eight advertised windows, FCHECK aliases, optional preset, output Adler-32, bounded packet reader and preset-aware writers | The ordinary writer uses the full window. [Transfer](WrapperTransfer.md) can lower the declaration. Verify the entire supplied preset before trimming history. [Catalogue ambiguity](ZlibPresetShortestConflict.md) is possible even with two matching checksums. |
| gzip | Nonempty concatenations, optional fields, FHCRC, XLEN skipping, suffix and cumulative credit, header and member writer | The member reader skips opaque XLEN bytes. Use the [structured profile](GzipExtraWriter.md) separately for subfield interpretation. Filesystem metadata handling belongs to the application. |
| Zstandard | Standard and skippable frames, all block and literal modes, sequence tables, repeats, dictionary files, checksums and streaming | Keep window, repeat and sequence count policies explicit. [Assignment checks](ZstdCatalogueProfiles.md) take external evidence. Writers search the documented sets of codebooks and schedules. |
| HTTP Zstandard | Window policy on all standard frames, including single segments and concatenation | Check the advertised window, including when output and history occupancy are zero. HTTP negotiation lies outside the codec. |
| Brotli | Stored, metadata and compressed blocks, all context modes, switching, static words, transforms, bounded continuations and multiple encoders | The reader admits more layouts than the writer searches. Verify activity cutoffs and the [adjacency correction](BrotliSwitchRule.md) at each specialization. |
| Shared Brotli | Dictionary serialization, custom transforms, prefix references, large windows, continued decoding, framing and explicit policy alternatives | [Packet extraction](ContainerPacketExecution.md) consumes framing incrementally. Explicit convention, padding, reference and checksum choices remain necessary. Key agreement and independent whole-container interoperability are open. |

## Clause families

| Standard and clauses | Obligation | Evidence |
|---|---|---|
| [1951](https://www.rfc-editor.org/rfc/rfc1951.html) §§3.1–3.2.2 | Packing, bit order, canonical codes | [Packing](Bits.md) and [canonical construction](PrefixCodes.md) |
| 1951 §§3.2.3–3.2.4 | Blocks, termination, stored data | [Stream and stored proofs](Deflate.md), [mixed block optimization](BlockCuts.md) |
| 1951 §3.2.5 | Lengths, distances and overlapping copies | [Token semantics](Replay.md) and [strict band mapping](Fixed.md) |
| 1951 §§3.2.6–3.2.7 | Fixed and dynamic codes, tree repetitions, reserved symbols | [Fixed](Fixed.md) and [dynamic trees](Dynamic.md), [trained block writer](DynamicBooks.md), [learned path prices](Reprice.md) |
| 1951 §3.3 | Full legal range and compliance | [Profile-qualified stream proofs](Deflate.md), [machine agreement and the 32-width case](DeflateMachine.md), [packet invariance and tight bounds](WireReplay.md), [exact token-derived summaries](Inspect.md). [Preset and window requirements](HistoryCredit.md), [block surgery](Splice.md) |
| [8878](https://www.rfc-editor.org/rfc/rfc8878.html) §3 | Parameter support and rejection messages | [Typed packet and pull diagnostics](ZstdDiagnostics.md) |
| 8878 §§3.1–3.1.1.2 | Frames, checksums, window, block headers, raw and RLE blocks | [Framing and plain blocks](ZstdFrames.md), [checksum and assembly](ZstdDecoder.md), [periodic checksum and exact cache frontier](PeriodicHash.md), [packetized series and bounds](ZstdStream.md). [Inspection and retargeting](ZstdRetarget.md), [multi-frame planning](ZstdArchive.md) |
| 8878 §3.1.1.3 | Compressed blocks, literal modes and sequence coding | [Sequences](SequenceWire.md), [literals](ZstdLiterals.md), [block assembly](ZstdDecoder.md), [full compressed-frame writer](ZstdGroups.md), [all literal modes](LiteralTrees.md). [Count interpretations](ZstdSequenceCounts.md), [block normalization](ZstdBlockPatch.md), [series equivalence](ZstdNormalization.md) |
| 8878 §§3.1.1.4–3.1.2 | Sequence execution, repeat offsets, skippable frames and concatenation | [Sequence semantics](RepeatStates.md), [framing and skips](ZstdFrames.md), [minimum skip state](ByteDriver.md), [exact history and dictionary crossings](ZstdSources.md). [Exact series collection](ZstdCollector.md) |
| 8878 §4.1 | Finite State Entropy tables, reverse bits and transitions | [Description and layout proofs](FSE.md), [interleaving](SequenceWire.md), [unrestricted transmitted offsets and exact description span](OffsetSpan.md), [compact FSE construction](LiveTables.md), [packed frequency parsing](PackedCounts.md), [optimal continuation schedules](RunScheduling.md) |
| 8878 §4.2 | Huffman weights, tree construction and literal streams | [Literal section proofs](ZstdLiterals.md), [minimax weights](WeightBank.md), [sparse wire optimization](SparseFSE.md), [tree training and reuse](LiteralTrees.md), [dual-state credit and sharp size cutoffs](DictionaryWriter.md) |
| 8878 §5 and appendix A | Dictionaries, offsets and predefined tables | [Predefined cells](FSE.md), [dictionary parsing](ZstdDecoder.md), [formatted writer, feasible spellings and six-byte literal tree](DictionaryWriter.md), [frame writer and repeated tables](DictionaryFrames.md) |
| [9659](https://www.rfc-editor.org/rfc/rfc9659.html) §§3, 5.1 | HTTP zstd window rules separate from general frames | [Window predicates and plain profile](ZstdFrames.md), [composed profile](ZstdDecoder.md). [Content-coding profile migration](ZstdHTTPMigration.md), [extremal frame series](ZstdRising.md) |
| [1950](https://www.rfc-editor.org/rfc/rfc1950.html) §§2.1–2.3 | Header, dictionary identifier, payload, Adler-32 and compliance | [Wrapper proofs](Wrappers.md), [incremental header scanning](HeaderScans.md), [minimal opening states](ZlibMinimum.md), [symbolic copies, arithmetic and preset reset](AdlerCopy.md), [compressed-domain inspection](Inspect.md), [streaming](StreamingWrappers.md). [Rebinding](ZlibRebind.md) and [removal constraints](PresetRemoval.md) |
| [1952](https://www.rfc-editor.org/rfc/rfc1952.html) §§2.1–2.3.1.2 | Members, fields, optional header CRC, flags and extras | [Wrapper proofs](Wrappers.md), [incremental optional fields](HeaderScans.md), [streaming](StreamingWrappers.md) |
| 1952 §§2.3.1, 2.3.1.2 | Payload, CRC-32, ISIZE, member boundaries and compliance | [Wrapper proofs](Wrappers.md), [arbitrary splits](StreamingWrappers.md), [symbolic match trailer](CRCCopy.md), [compressed-domain inspection and series composition](Inspect.md). [Compressed cursors](MemberCursor.md) and [member merging](Meld.md) |
| [7932](https://www.rfc-editor.org/rfc/rfc7932.html) §§1.5–4 | Packing, prefix codes, insert/copy lengths and distances | [Prefix codes](BrotliCodes.md), [exact run spelling and flat codes](BrotliRuns.md), [complete prefix descriptions](BrotliBooks.md), [singleton decoding](BrotliCollapse.md), [flat minima](BrotliFlat.md), [lengths and distances](BrotliCommands.md), [numeric inverse and LZ emission](BrotliPhrases.md), [recent aliases](BrotliRecent.md) |
| 7932 §§2, 5–7 | Block types, context modeling and maps | [Contexts](BrotliDictionary.md), [maps](BrotliCommands.md), [switch adjacency](BrotliSwitchRule.md), [sharp coding-header bounds and complete 256-type streams](BrotliHeaderLimit.md), [staged grammar reads](BrotliStaged.md), [24-bit field cuts and schedule selection](BrotliFields.md) |
| 7932 §8 and appendices A–B | Static dictionary and transforms | [Checked data and addressing bounds](BrotliDictionary.md) |
| 7932 §§9–10 | Headers, meta-blocks, metadata, decoding and termination | [Stream equivalence and two writers](BrotliStreams.md), [general final insertion](BrotliFlat.md), [trained literal streams](BrotliTraining.md), [resumption and work bound](BrotliResume.md), [rolling history and exact information floor](BrotliRolling.md), [metadata writer and stored-data cuts](BrotliRaw.md), [quota delivery](BrotliQuota.md), [interruptible insertions](BrotliLiterals.md), [pending input caps](BrotliInput.md), [bounded header continuations](BrotliCheckpoints.md). [Resolved address traces](BrotliCommandTrace.md) and [window changes](BrotliScan.md) |
| [9841](https://www.rfc-editor.org/rfc/rfc9841.html) §§1–5 | Shared dictionaries, transforms, varints and dictionary stream | [Dictionary grammar, round trip and selection](SharedDictionary.md) |
| 9841 §§6–7 | Large-window and shared compressed streams | [Window grammar](BrotliStreams.md), [distance cutoffs and word-size profiles](BrotliCutoff.md), [shared copy dispatch](BrotliReplay.md), [independent pulls and eviction](BrotliHistory.md), [streaming decoder](BrotliRolling.md), [large-window pause witness](BrotliInput.md), [staged packet decoding](BrotliCheckpoints.md). [Shared streams and crossing discrepancy](SharedDictionary.md), [split writer](SharedSplit.md). [Mode bridge](BrotliModeStream.md), [dictionary suffix transformation](BrotliPaired.md), [multi-file application](SharedGroupWriter.md) |
| 9841 §§8.1–8.3 | Container, chunks, codec headers, flags and metadata | [Wire grammar and footer conflict](ContainerWire.md) |
| 9841 §§8.4.1–8.4.12 | Ordering, resources, continuation, dictionary references, hashes, metadata repeats, directory and footer | [Syntax](ContainerWire.md), [order, directory and footer](ContainerLayout.md). [Explicit-key checksum](Highway.md). [Dictionary resolution and resource effects](ContainerSources.md). [Whole-file extraction, continuation and exact budget](ContainerExecution.md). Profile qualifications apply. [Footer suffix](ContainerFooterMinimum.md), [directory lookup](ContainerDirectoryJump.md), [charge guard](ContainerHintGuard.md) and [reused samples](ContainerChargeCache.md) |

## What the latest refinements preserve

| Boundary | Checked scope | Limits and separate decisions |
|---|---|---|
| DEFLATE §3.2.5 | [Ordinary overlap](Replay.md), [strict and alternate 258 spellings](DeflateLengthAlias.md), [alternate streams](DeflateAliasStream.md) and [strict conversion](DeflateStrictTransfer.md) | The experimental 284 plus 31 spelling stays in its own reader. The normal parser rejects it. Conversion optimizes a stated repair menu. |
| RFCs 1950 and 1952 | [Alternate wrappers](DeflateAliasWrappers.md), [preset set resolution](ZlibPresetFileDecision.md), [one parsed payload](ZlibPresetProjectedFile.md) and [indexed gzip fields](GzipExtraIndex.md) | A set of application-supplied presets can leave more than one distinct accepted output. Never resolve an ambiguous preset by list order. |
| RFC 8878 §§3, 5–7 | [Selection and packet equivalence](ZstdCatalogueSeries.md), [distribution policies](ZstdCatalogueProfiles.md) and [end-to-end private ID allocation](ZstdAllocationEndToEnd.md) | ID reassignment needs coordinated sender and receiver state. A reserved number passing a local policy does not establish public registration. |
| RFC 9659 §3 | [Scheduled profile proof](ReservationFrameProfile.md) and [original incremental witness](VerifiedErrata.md#the-http-window) | The upper bound is inclusive at 8,388,608 bytes. Supporting all permitted inputs is distinct from rejecting a larger window under the repository's strict policy. Keep the advertised window separate from allocation. |
| RFC 7932 §§9–10 and RFC 9841 §§5–7 | [Arbitrary cuts](ReservationGrowDecode.md), [serialized dictionary](ReservationGrowPreset.md), [all 68 width encodings](ReservationGrowWindows.md) and [shortened history](ReservationCompactRecovery.md) | A completed last block can have illegal padding. The one-byte [counterexample](ReservationGrowPadding.md) survives even at zero output. |
| RFC 9841 §8 | [Incremental extraction](ContainerPacketExecution.md), [exact admission](ContainerPacketCredit.md) and [retained logical data](ContainerPacketRetention.md) | A committed chunk still needs its full encoded body. The decoded bank can retain hidden resources and directory data. Neither parameter alone bounds every allocation. |
| RFC 9841 §§8.2, 8.4 | [Disjoint channel storage](ContainerRollingUnion.md), [packet refinement](ContainerRollingPackets.md), [reachable prefix bound](ContainerRollingPrefix.md) and [total transfer debit](ContainerRollingInvoice.md) | A keep operation may expose early literals or release committed bytes from an empty compressed input. In the worst case the entire decoded channel prefix is still owed. The [outer containers](ContainerRollingCorpus.md) are generated in Lean. |
| RFC 9841 §§8.1, 8.4.11–12 | [Translation between conventions](ContainerProfileFlag.md), [four layout tests](ContainerProfileBounded.md) and [one extraction with explicit diagnostics](ContainerProfileArchives.md) | Two convention choices times two placement rules yield [five distinguishable layout reports](ContainerProfileMasks.md) including rejection. Successful interpretations give the same export. Require success under the selected policy. |

The scheduled implementations preserve the ordinary acceptance contracts
for [raw DEFLATE](ReservationCompactInflate.md),
[gzip and zlib](ReservationCompactWrappers.md),
[Zstandard](ReservationCompactFrames.md) and
[ordinary and Shared Brotli](ReservationCompactRecovery.md).
Their [complete-member controls](ReservationTransferCorpus.md) complement
the grammar proofs. A token-array driver, a frame-list driver and an
incremental compressed-input driver expose different streaming behavior.
For incremental use, follow the packet and pull results in the clause table.

## Interpretation choices and remaining work

The [verified errata audit](VerifiedErrata.md) covers all five
verified corrections in the [recorded RFC Editor snapshot](Data/Errata.tsv).
The [registry review](Registry.md) records all twelve additional dispositions.
The verified-corrections study links the 8 MiB profile to arbitrary packetizations of a
full Zstandard series. Recheck the registry on future audits.

Keep the following qualifications visible in any claim of coverage.

- DEFLATE has explicit tree-completeness and length-code
  interpretations. The broad relation and the wrapper profile
  make distinct claims. The complete-tree reader admits the stated
  one-bit singleton and absent-distance exceptions. The canonical
  profile explores other prefix-free incomplete trees.
- The original code-31 limit is now an optional column profile.
  The general reader admits arbitrary finite transmitted offset
  alphabets. The packet driver reports specific window, dictionary
  and output refusals. Provisioning a validated dictionary and
  proving a registration fact remain caller responsibilities.
- The Brotli distance comparison is qualified by active range.
  Shared crossing behavior varies across implementations.
  The RFC 9841 main-format and ordering footer rules conflict.
  The container uses an explicit convention and caller-supplied
  checksum key. No external container interoperability has
  been established. The [joint result](ContainerProfileComplete.md) asserts
  full extraction success under a reported profile. It does not settle
  which conflicting text another implementation selected.
- The section numbers cover codec semantics. The application determines
  how to handle resource filenames, dictionary delivery and HTTP negotiation.
  Validity proofs cover the stated data and resources. No claim about the performance or
  safety of a native port follows from the Lean models.

Use the RFC Editor records for
[1952](https://www.rfc-editor.org/rfc/inline-errata/rfc1952.html),
[8878](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html) and
[7932](https://www.rfc-editor.org/rfc/inline-errata/rfc7932.html)
to track verified corrections. An executable resource cap does not narrow
the validity relation. Record an out-of-budget result separately from a
malformed stream.

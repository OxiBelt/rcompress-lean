# Coverage ledger

Each row is open unless linked to evidence. Partial rows record only the
specified features. Completion requires an independent relation, executable
encoder and decoder coverage, soundness, decoder completeness, round trip,
streaming and applicable bounds, plus valid and invalid vectors. Subdivide
rows by clause when implementation starts. Check errata before closing a
row. Record differing interpretations separately from normative rules.

| Standard and clauses | Obligation | Evidence |
|---|---|---|
| [1951](https://www.rfc-editor.org/rfc/rfc1951.html) §§3.1–3.2.2 | Packing, bit order, canonical codes | [Packing](Bits.md) and [canonical construction](PrefixCodes.md) |
| 1951 §§3.2.3–3.2.4 | Blocks, termination, stored data | [Stream and stored proofs](Deflate.md), [mixed block optimization](BlockCuts.md) |
| 1951 §3.2.5 | Lengths, distances and overlapping copies | [Token semantics](Replay.md) and [strict band mapping](Fixed.md) |
| 1951 §§3.2.6–3.2.7 | Fixed and dynamic codes, tree repetitions, reserved symbols | [Fixed](Fixed.md) and [dynamic trees](Dynamic.md), [trained block writer](DynamicBooks.md), [learned path prices](Reprice.md) |
| 1951 §3.3 | Full legal range and compliance | [Profile-qualified stream proofs](Deflate.md), [machine agreement and the 32-width case](DeflateMachine.md), [packet invariance and tight bounds](WireReplay.md), [exact token-derived summaries](Inspect.md) |
| [8878](https://www.rfc-editor.org/rfc/rfc8878.html) §3 | Parameter support and rejection messages | [Typed packet and pull diagnostics](ZstdDiagnostics.md) |
| 8878 §§3.1–3.1.1.2 | Frames, checksums, window, block headers, raw and RLE blocks | [Framing and plain blocks](ZstdFrames.md), [checksum and assembly](ZstdDecoder.md), [periodic checksum and exact cache frontier](PeriodicHash.md), [packetized series and bounds](ZstdStream.md) |
| 8878 §3.1.1.3 | Compressed blocks, literal modes and sequence coding | [Sequences](SequenceWire.md), [literals](ZstdLiterals.md), [block assembly](ZstdDecoder.md), [full compressed-frame writer](ZstdGroups.md), [all literal modes](LiteralTrees.md) |
| 8878 §§3.1.1.4–3.1.2 | Sequence execution, repeat offsets, skippable frames and concatenation | [Sequence semantics](RepeatStates.md), [framing and skips](ZstdFrames.md), [minimum skip state](ByteDriver.md), [exact history and dictionary crossings](ZstdSources.md) |
| 8878 §4.1 | Finite State Entropy tables, reverse bits and transitions | [Description and layout proofs](FSE.md), [interleaving](SequenceWire.md), [unrestricted transmitted offsets and exact description span](OffsetSpan.md), [compact FSE construction](LiveTables.md), [packed frequency parsing](PackedCounts.md), [optimal continuation schedules](RunScheduling.md) |
| 8878 §4.2 | Huffman weights, tree construction and literal streams | [Literal section proofs](ZstdLiterals.md), [minimax weights](WeightBank.md), [sparse wire optimization](SparseFSE.md), [tree training and reuse](LiteralTrees.md), [dual-state credit and sharp size cutoffs](DictionaryWriter.md) |
| 8878 §5 and appendix A | Dictionaries, offsets and predefined tables | [Predefined cells](FSE.md), [dictionary parsing](ZstdDecoder.md), [formatted writer, feasible spellings and six-byte literal tree](DictionaryWriter.md), [frame writer and repeated tables](DictionaryFrames.md) |
| [9659](https://www.rfc-editor.org/rfc/rfc9659.html) §§3, 5.1 | HTTP zstd window rules separate from general frames | [Window predicates and plain profile](ZstdFrames.md), [composed profile](ZstdDecoder.md) |
| [1950](https://www.rfc-editor.org/rfc/rfc1950.html) §§2.1–2.3 | Header, dictionary identifier, payload, Adler-32 and compliance | [Wrapper proofs](Wrappers.md), [incremental header scanning](HeaderScans.md), [minimal opening states](ZlibMinimum.md), [symbolic copies, arithmetic and preset reset](AdlerCopy.md), [compressed-domain inspection](Inspect.md), [streaming](StreamingWrappers.md) |
| [1952](https://www.rfc-editor.org/rfc/rfc1952.html) §§2.1–2.3.1.2 | Members, fields, optional header CRC, flags and extras | [Wrapper proofs](Wrappers.md), [incremental optional fields](HeaderScans.md), [streaming](StreamingWrappers.md) |
| 1952 §§2.3.1, 2.3.1.2 | Payload, CRC-32, ISIZE, member boundaries and compliance | [Wrapper proofs](Wrappers.md), [arbitrary splits](StreamingWrappers.md), [symbolic match trailer](CRCCopy.md), [compressed-domain inspection and series composition](Inspect.md) |
| [7932](https://www.rfc-editor.org/rfc/rfc7932.html) §§1.5–4 | Packing, prefix codes, insert/copy lengths and distances | [Prefix codes](BrotliCodes.md), [exact run spelling and flat codes](BrotliRuns.md), [complete prefix descriptions](BrotliBooks.md), [singleton decoding](BrotliCollapse.md), [flat minima](BrotliFlat.md), [lengths and distances](BrotliCommands.md), [numeric inverse and LZ emission](BrotliPhrases.md), [recent aliases](BrotliRecent.md) |
| 7932 §§2, 5–7 | Block types, context modeling and maps | [Contexts](BrotliDictionary.md), [maps](BrotliCommands.md), [switch adjacency](BrotliSwitchRule.md), [sharp coding-header bounds and complete 256-type streams](BrotliHeaderLimit.md), [staged grammar reads](BrotliStaged.md), [24-bit field cuts and schedule selection](BrotliFields.md) |
| 7932 §8 and appendices A–B | Static dictionary and transforms | [Checked data and addressing bounds](BrotliDictionary.md) |
| 7932 §§9–10 | Headers, meta-blocks, metadata, decoding and termination | [Stream equivalence and two writers](BrotliStreams.md), [general final insertion](BrotliFlat.md), [trained literal streams](BrotliTraining.md), [resumption and work bound](BrotliResume.md), [rolling history and exact information floor](BrotliRolling.md), [metadata writer and stored-data cuts](BrotliRaw.md), [quota delivery](BrotliQuota.md), [interruptible insertions](BrotliLiterals.md), [pending input caps](BrotliInput.md), [bounded header continuations](BrotliCheckpoints.md) |
| [9841](https://www.rfc-editor.org/rfc/rfc9841.html) §§1–5 | Shared dictionaries, transforms, varints and dictionary stream | [Dictionary grammar, round trip and selection](SharedDictionary.md) |
| 9841 §§6–7 | Large-window and shared compressed streams | [Window grammar](BrotliStreams.md), [distance cutoffs and word-size profiles](BrotliCutoff.md), [shared copy dispatch](BrotliReplay.md), [independent pulls and eviction](BrotliHistory.md), [streaming decoder](BrotliRolling.md), [large-window pause witness](BrotliInput.md), [staged packet decoding](BrotliCheckpoints.md). [Shared streams and crossing discrepancy](SharedDictionary.md), [split writer](SharedSplit.md). |
| 9841 §§8.1–8.3 | Container, chunks, codec headers, flags and metadata | [Wire grammar and footer conflict](ContainerWire.md) |
| 9841 §§8.4.1–8.4.12 | Ordering, resources, continuation, dictionary references, hashes, metadata repeats, directory and footer | [Syntax](ContainerWire.md), [order, directory and footer](ContainerLayout.md). [Explicit-key checksum](Highway.md). [Dictionary resolution and resource effects](ContainerSources.md). [Whole-file extraction, continuation and exact budget](ContainerExecution.md). Profile qualifications apply. |

## Corrections and remaining coverage

The [verified errata audit](VerifiedErrata.md) covers all five
verified corrections in the [recorded RFC Editor snapshot](Data/Errata.tsv).
It links the 8 MiB profile to arbitrary packetizations of a
full Zstandard series. Recheck the registry on future audits.

Keep the following qualifications visible in any claim of coverage.

- DEFLATE has explicit tree-completeness and length-code
  interpretations. The broad relation and the wrapper profile
  are different claims. Audit the optional fields and incomplete
  alphabets separately when comparing external implementations.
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
  been established.
- The section numbers cover codec semantics, not application
  behavior such as resource filenames, delivery of dictionary
  files or HTTP negotiation. Validity proofs cover the stated
  data and resources. No claim about the performance or
  safety of a native port follows from the Lean models.

Use the RFC Editor records for
[1952](https://www.rfc-editor.org/rfc/inline-errata/rfc1952.html),
[8878](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html) and
[7932](https://www.rfc-editor.org/rfc/inline-errata/rfc7932.html)
to track verified corrections. An executable resource cap does not narrow
the validity relation. Record an out-of-budget result separately from a
malformed stream.

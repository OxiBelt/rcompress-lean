# Selected proof entry points

Read the [scope and policy choices](Standards.md) before using these results.
Each link identifies a theorem and the module that declares it.
The adjacent handoff explains its premises and experiments.
The clause associations are reviewed interpretations. The Lean check
resolves names and source modules. It does not translate RFC prose.

Regenerate from the repository root with `lake env lean Evidence.lean`.

## RFC 1950

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) | CM, CINFO, FCHECK and flag decomposition | [`Zlib.Header.read_iff`](../RCompress/Formats/Zlib.lean) | [Wrappers](Wrappers.md) |
| [2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) | Two distinct check values for exactly two choices of exponent and hints | [`Zlib.Opening.Direct.aliases`](../RCompress/Formats/Zlib/FlagAliases.lean) | [ZlibMinimum](ZlibMinimum.md) |
| [2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) | Dictionary presence and complete identifier before history truncation | [`Zlib.seed_iff`](../RCompress/Formats/Zlib.lean) | [Wrappers](Wrappers.md) |
| [2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) | Window-constrained payload, big-endian checksum and unread suffix | [`Zlib.read_iff`](../RCompress/Formats/Zlib.lean) | [Wrappers](Wrappers.md) |
| [2.3](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.3) | Strict single-stream acceptance, supplied-preset policy and credit | [`Zlib.decode_iff`](../RCompress/Formats/Zlib.lean) | [Wrappers](Wrappers.md) |
| [2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) | Dictionary-aware wrapping of a proved payload | [`Zlib.wrap_valid`](../RCompress/Formats/Zlib.lean) | [Wrappers](Wrappers.md) |
| [2.3](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.3) | Packetized opening, DEFLATE and trailer | [`Zlib.Incremental.result`](../RCompress/Formats/Zlib/ZlibStream.lean) | [StreamingWrappers](StreamingWrappers.md) |

## RFC 1951

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [3.1.1](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.1.1) | Packing with final byte alignment | [`Wire.unpack_pack`](../RCompress/Core/Packing.lean) | [Bits](Bits.md) |
| [3.2.2](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.2) | Canonical code reader for admissible width vectors | [`PrefixCode.canonical_exact`](../RCompress/Prefix/Book.lean) | [PrefixCodes](PrefixCodes.md) |
| [3.2.6](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.6) | Fixed-alphabet symbol readback | [`Deflate.fixed_iff`](../RCompress/Formats/Deflate/Fixed.lean) | [Fixed](Fixed.md) |
| [3.2.3](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.3) | Block-reader soundness with alignment and output credit | [`Deflate.readBlock_sound`](../RCompress/Formats/Deflate/Blocks.lean) | [Deflate](Deflate.md) |
| [3.2.4](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.4) | Alignment, LEN and NLEN, exact stored payload | [`Deflate.Stored.read_iff`](../RCompress/Formats/Deflate/Stored.lean) | [Deflate](Deflate.md) |
| [3.2.5](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5) | Length and distance item with the selected extra-bit interpretation | [`Deflate.readItem_exact`](../RCompress/Formats/Deflate/Item.lean) | [Fixed](Fixed.md) |
| [3.2.5](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5) | Distance and overlap application in the fused interpreter | [`Deflate.Fused.read_iff`](../RCompress/Formats/Deflate/Fused.lean) | [Deflate](Deflate.md) |
| [3.2.6](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.6) | Fixed writer round trip | [`Deflate.fixed_roundtrip`](../RCompress/Formats/Deflate/Single.lean) | [Fixed](Fixed.md) |
| [3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7) | Code-length repetitions in a bounded width vector | [`Deflate.Dynamic.widths_iff`](../RCompress/Formats/Deflate/Widths.lean) | [Dynamic](Dynamic.md) |
| [3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7) | Transmitted codebooks under an explicit tree rule | [`Deflate.Dynamic.header_iff`](../RCompress/Formats/Deflate/Dynamic.lean) | [Dynamic](Dynamic.md) |
| [3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7) | Trained dynamic payload and header writer | [`Deflate.Training.roundtrip`](../RCompress/Formats/Deflate/TrainedWriter.lean) | [DynamicBooks](DynamicBooks.md) |
| [3.3](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.3) | Arbitrary block sequence and exact byte suffix | [`Deflate.stream_iff`](../RCompress/Formats/Deflate/Streams.lean) | [Deflate](Deflate.md) |
| [3.3](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.3) | Byte-packet decoder agreement | [`Deflate.Streaming.composed`](../RCompress/Formats/Deflate/PacketDecoder.lean) | [WireReplay](WireReplay.md) |
| [4](https://www.rfc-editor.org/rfc/rfc1951.html#section-4) | Round trip of stored, fixed or dynamic selection for a supplied parse | [`Deflate.selected_roundtrip`](../RCompress/Formats/Deflate/Encode.lean) | [Deflate](Deflate.md) |
| [3.2.5](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5) | Reported 7764, extra bits in consumption order | [`Review.extra14`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |
| [3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7) | Reported 8429, an all-zero distance vector emits no symbol | [`Review.no_symbol`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |

## RFC 1952

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [2.3](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3) | Nonempty member sequence under a cumulative limit | [`Gzip.decode_iff`](../RCompress/Formats/Gzip/Member.lean) | [Wrappers](Wrappers.md) |
| [2.3.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1) | Optional fields, reserved flags, header CRC and suffix | [`Gzip.read_iff`](../RCompress/Formats/Gzip/Header.lean) | [Wrappers](Wrappers.md) |
| [2.3.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1) | Member payload, CRC32 and ISIZE | [`Gzip.member_iff`](../RCompress/Formats/Gzip/Member.lean) | [Wrappers](Wrappers.md) |
| [2.3.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1) | Generator with arbitrary valid header and proved raw payload | [`Gzip.wrap_spec`](../RCompress/Formats/Gzip/Member.lean) | [Wrappers](Wrappers.md) |
| [2.3.1.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1.1) | Subfield interpretation with nonreserved second identifier | [`Gzip.subfield_iff`](../RCompress/Formats/Gzip/Fields.lean) | [Wrappers](Wrappers.md) |
| [2.3.1.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1.1) | Verified correction 7517, identifier spelling | [`Gzip.Errata.eid7517`](../RCompress/Spec/Apollo.lean) | [VerifiedErrata](VerifiedErrata.md) |
| [2.3.1.2](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1.2) | Streaming member sequence | [`Gzip.Incremental.exact`](../RCompress/Formats/Gzip/GzipFile.lean) | [StreamingWrappers](StreamingWrappers.md) |

## RFC 8878

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3) | Typed packet diagnostics projected to ordinary success or failure | [`Zstd.Report.exact`](../RCompress/Pipeline/ZstdReportPacket.lean) | [ZstdDiagnostics](ZstdDiagnostics.md) |
| [3.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1) | Entire nonempty series under the window, dictionary and output policy | [`Zstd.decode_iff`](../RCompress/Formats/Zstd/Decoder.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [3.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1) | Arbitrary packetization including frame concatenation | [`Zstd.Incremental.file_exact`](../RCompress/Formats/Zstd/StreamSeries.lean) | [ZstdStream](ZstdStream.md) |
| [3.1.1.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1) | Header, optional size, dictionary ID and window declaration | [`Zstd.header_iff`](../RCompress/Formats/Zstd/Header.lean) | [ZstdFrames](ZstdFrames.md) |
| [3.1.1.1.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.1) | Reserved-bit checks and descriptor decomposition | [`Zstd.Descriptor.read_iff`](../RCompress/Formats/Zstd/Header.lean) | [ZstdFrames](ZstdFrames.md) |
| [3.1.1.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.1.5) | Seed-zero 64-bit digest grouping | [`Zstd.XXH.digest_iff`](../RCompress/Formats/Zstd/Checksum.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [3.1.1.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.2) | Block header, maximum extent and last flag | [`Zstd.Block.read_iff`](../RCompress/Formats/Zstd/Block.lean) | [ZstdFrames](ZstdFrames.md) |
| [3.1.1.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.2) | Raw and RLE writer round trip | [`Zstd.roundtrip`](../RCompress/Formats/Zstd/Decoder.lean) | [ZstdFrames](ZstdFrames.md) |
| [3.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3) | Compressed block meaning, execution tracks and output credit | [`Zstd.part_iff`](../RCompress/Formats/Zstd/DecodeBlocks.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [3.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3) | Grouped writer with compressed candidates | [`Zstd.Group.roundtrip`](../RCompress/Formats/Zstd/GroupStream.lean) | [ZstdGroups](ZstdGroups.md) |
| [3.1.1.3.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.1) | Literal sections including all four types | [`Zstd.Literals.exact_read`](../RCompress/Formats/Zstd/Literals.lean) | [ZstdLiterals](ZstdLiterals.md) |
| [3.1.1.3.1.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.1.1) | Verified correction 7297, minimum four-stream sizes | [`Zstd.Literals.Lane.eid7297`](../RCompress/Cost/LaneCost.lean) | [VerifiedErrata](VerifiedErrata.md) |
| [3.1.1.3.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2) | Sequence counts, entropy state and bit consumption | [`Zstd.Seq.section_exact`](../RCompress/Formats/Zstd/Section.lean) | [SequenceWire](SequenceWire.md) |
| [3.1.1.3.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1) | First-byte and numeric-zero interpretations kept separate | [`Zstd.Seq.Count.transported`](../RCompress/Formats/Zstd/SectionNormalize.lean) | [ZstdSequenceCounts](ZstdSequenceCounts.md) |
| [3.1.1.3.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1) | Normalization and the numeric-zero series extension | [`Zstd.Compact.decode_with`](../RCompress/Formats/Zstd/ProjectionExact.lean) | [ZstdNormalization](ZstdNormalization.md) |
| [3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.4) | History, matches and literal availability | [`Zstd.execute_iff`](../RCompress/Formats/Zstd/Sequences.lean) | [ZstdSources](ZstdSources.md) |
| [3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5) | Repeated offset update | [`Zstd.resolve_iff`](../RCompress/Formats/Zstd/Repeat.lean) | [RepeatStates](RepeatStates.md) |
| [3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5) | Verified correction 6442, table trace with the prose update | [`Zstd.Errata.eid6442`](../RCompress/Spec/CorrectedStates.lean) | [VerifiedErrata](VerifiedErrata.md) |
| [3.1.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.2) | Standard and skippable frame boundaries | [`Zstd.frame_iff`](../RCompress/Formats/Zstd/Frames.lean) | [ZstdFrames](ZstdFrames.md) |
| [4.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.1) | Transmitted FSE description | [`Zstd.FSE.description_iff`](../RCompress/Formats/Zstd/FSE/Description.lean) | [FSE](FSE.md) |
| [4.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.1) | Reverse bitstream termination | [`Zstd.Reverse.read_iff`](../RCompress/Formats/Zstd/Reverse.lean) | [FSE](FSE.md) |
| [4.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.1) | Interleaved sequence payload | [`Zstd.Seq.payload_exact`](../RCompress/Formats/Zstd/Chain.lean) | [SequenceWire](SequenceWire.md) |
| [4.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.2) | Literal weights and reconstructed codebook | [`Zstd.Huffman.book_iff`](../RCompress/Formats/Zstd/Huffman/Header.lean) | [ZstdLiterals](ZstdLiterals.md) |
| [5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5) | Formatted dictionary under either repeat rule | [`Zstd.dictionary_iff`](../RCompress/Formats/Zstd/Dictionary.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5) | Raw dictionary content | [`Zstd.raw_dictionary_iff`](../RCompress/Formats/Zstd/Dictionary.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5) | Formatted dictionary spelling readback | [`Zstd.Dict.inverts`](../RCompress/Formats/Zstd/Dict/DictFormat.lean) | [DictionaryWriter](DictionaryWriter.md) |
| [6](https://www.rfc-editor.org/rfc/rfc8878.html#section-6) | Frame decoding with caller-provided dictionary resolution | [`Zstd.frame_exact`](../RCompress/Formats/Zstd/Decoder.lean) | [ZstdDecoder](ZstdDecoder.md) |
| [A](https://www.rfc-editor.org/rfc/rfc8878.html#appendix-A) | Verified correction 6441, state-zero entries in the three tables | [`Zstd.Errata.eid6441`](../RCompress/Spec/CorrectedStates.lean) | [VerifiedErrata](VerifiedErrata.md) |
| [3.1.1.3.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.1.4) | Reported 8668, only fresh literals replace the tree | [`Review.retain_tree`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |
| [3.1.1.3.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1) | Low two mode bits are zero in every accepted spelling | [`Review.sequence_reserved`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |
| [3.1.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.3) | Caller-supplied registration in public mode | [`Review.registration`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |
| [4.2.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.2.2) | Reported 8195, contrasting worked literal streams | [`Experiments.Weights.example_order`](../RCompress/Experiments/Weights.lean) | [Registry](Registry.md) |
| [5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5) | Zero repeat rejection in both dictionary profiles | [`Review.positive_repeats`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |

## RFC 9659

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [3](https://www.rfc-editor.org/rfc/rfc9659.html#section-3) | HTTP window limit at raw descriptor level | [`Zstd.HTTP.gate_iff`](../RCompress/Formats/Zstd/HTTPGate.lean) | [ZstdHTTPMigration](ZstdHTTPMigration.md) |
| [5.1](https://www.rfc-editor.org/rfc/rfc9659.html#section-5.1) | HTTP zstd content coding under arbitrary packetization | [`Zstd.HTTP.packets`](../RCompress/Formats/Zstd/HTTPGate.lean) | [VerifiedErrata](VerifiedErrata.md) |

## RFC 7932

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [2](https://www.rfc-editor.org/rfc/rfc7932.html#section-2) | Different adjacent block types in the same category | [`Brotli.SwitchRule.exact`](../RCompress/Formats/Brotli/SwitchSemantics.lean) | [BrotliSwitchRule](BrotliSwitchRule.md) |
| [3](https://www.rfc-editor.org/rfc/rfc7932.html#section-3) | Codeword consumption including zero-bit singleton codes | [`Brotli.Code.exact`](../RCompress/Formats/Brotli/Code.lean) | [BrotliCodes](BrotliCodes.md) |
| [3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.5) | Run expansion against the bit reader | [`Brotli.Run.Expands.read`](../RCompress/Spec/WidthProgram.lean) | [BrotliRuns](BrotliRuns.md) |
| [3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.5) | Verified correction 5948, tight consecutive repeat witnesses | [`Brotli.Run.Extreme.sharpBoth`](../RCompress/Experiments/ChainWitness.lean) | [VerifiedErrata](VerifiedErrata.md) |
| [4](https://www.rfc-editor.org/rfc/rfc7932.html#section-4) | Numeric distances under the selected active-code limit | [`Brotli.Distances.inverse_read`](../RCompress/Formats/Brotli/Distance.lean) | [BrotliCutoff](BrotliCutoff.md) |
| [5](https://www.rfc-editor.org/rfc/rfc7932.html#section-5) | Command widths and the 704-symbol map | [`Brotli.command_roundtrip`](../RCompress/Formats/Brotli/Lengths.lean) | [BrotliCommands](BrotliCommands.md) |
| [6](https://www.rfc-editor.org/rfc/rfc7932.html#section-6) | Switch transition and remaining count | [`Brotli.switch_count`](../RCompress/Formats/Brotli/Switch.lean) | [BrotliCommands](BrotliCommands.md) |
| [7.1](https://www.rfc-editor.org/rfc/rfc7932.html#section-7.1) | Context function on the extracted lookup tables | [`Brotli.Context.context_eq`](../RCompress/Algorithms/ContextCount.lean) | [BrotliDictionary](BrotliDictionary.md) |
| [7.3](https://www.rfc-editor.org/rfc/rfc7932.html#section-7.3) | Coverage of the declared context-map alphabet | [`Brotli.covers_iff`](../RCompress/Formats/Brotli/Maps.lean) | [BrotliCommands](BrotliCommands.md) |
| [7.3](https://www.rfc-editor.org/rfc/rfc7932.html#section-7.3) | Equivalence of fused run expansion and inverse move-to-front | [`Brotli.MTF.fused`](../RCompress/Formats/Brotli/Move.lean) | [BrotliCommands](BrotliCommands.md) |
| [8](https://www.rfc-editor.org/rfc/rfc7932.html#section-8) | Static dictionary word addressing | [`Brotli.Dictionary.get_iff`](../RCompress/Formats/Brotli/Dictionary.lean) | [BrotliDictionary](BrotliDictionary.md) |
| [9.1](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.1) | Reader validity for the selected window mode | [`Brotli.window_valid`](../RCompress/Formats/Brotli/Header.lean) | [BrotliStreams](BrotliStreams.md) |
| [9.2](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.2) | Meta-block semantics and extent | [`Brotli.meta_iff`](../RCompress/Formats/Brotli/Meta.lean) | [BrotliStreams](BrotliStreams.md) |
| [9.3](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.3) | Bounded history and dictionary copies | [`Brotli.copy_iff`](../RCompress/Formats/Brotli/Copy.lean) | [BrotliReplay](BrotliReplay.md) |
| [10](https://www.rfc-editor.org/rfc/rfc7932.html#section-10) | Whole stream under the specified context and dictionary | [`Brotli.decode_iff`](../RCompress/Formats/Brotli/Stream.lean) | [BrotliStreams](BrotliStreams.md) |
| [10](https://www.rfc-editor.org/rfc/rfc7932.html#section-10) | Incremental agreement and arbitrary splitting | [`Brotli.Rolling.exact`](../RCompress/Formats/Brotli/RollingFeed.lean) | [BrotliRolling](BrotliRolling.md) |
| [10](https://www.rfc-editor.org/rfc/rfc7932.html#section-10) | Staged delivery under positive quota and field width at least 24 | [`Brotli.Micro.Split.exact`](../RCompress/Pipeline/HeaderPacket.lean) | [BrotliCheckpoints](BrotliCheckpoints.md) |
| [11](https://www.rfc-editor.org/rfc/rfc7932.html#section-11) | Phrase writer given schedule and book witnesses | [`Brotli.Encode.stream`](../RCompress/Formats/Brotli/PhraseStream.lean) | [BrotliPhrases](BrotliPhrases.md) |
| [11.1](https://www.rfc-editor.org/rfc/rfc7932.html#section-11.1) | Stored-block writer | [`Brotli.store_roundtrip`](../RCompress/Formats/Brotli/Store.lean) | [BrotliStreams](BrotliStreams.md) |
| [A](https://www.rfc-editor.org/rfc/rfc7932.html#appendix-A) | Word-list shape for the extracted built-in dictionary | [`Brotli.Standard.valid`](../RCompress/Formats/Brotli/Builtin.lean) | [BrotliDictionary](BrotliDictionary.md) |
| [B](https://www.rfc-editor.org/rfc/rfc7932.html#appendix-B) | Transform output-length bound | [`Brotli.Transform.bound`](../RCompress/Formats/Brotli/Transforms.lean) | [BrotliDictionary](BrotliDictionary.md) |
| [9.3](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.3) | Reported 6977, implicit distance leaves the category unchanged | [`Review.implicit_category`](../RCompress/Spec/Interpretations.lean) | [Registry](Registry.md) |
| [9.1](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.1) | Minimum window preserving all resolved addresses for a fixed mode | [`Brotli.Resize.preservation`](../RCompress/Formats/Brotli/MinWindow.lean) | [BrotliScan](BrotliScan.md) |

## RFC 9841

| Clause | Property | Theorem under `RCompress` | Handoff |
|---|---|---|---|
| [3.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.1) | Compiled dictionary lookup order and tables | [`Shared.File.compiled_valid`](../RCompress/Formats/Shared/Compile.lean) | [SharedDictionary](SharedDictionary.md) |
| [3.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.2) | LZ prefix dispatch under a fixed address trace | [`Brotli.Resize.copy_eq`](../RCompress/Formats/Brotli/AddressCopy.lean) | [BrotliAddresses](BrotliAddresses.md) |
| [4](https://www.rfc-editor.org/rfc/rfc9841.html#section-4) | Varint reader including redundant groups | [`Wire.Varint.read_iff`](../RCompress/Core/Varint.lean) | [SharedDictionary](SharedDictionary.md) |
| [5](https://www.rfc-editor.org/rfc/rfc9841.html#section-5) | Dictionary stream decoding | [`Shared.File.read_iff`](../RCompress/Formats/Shared/Dictionary.lean) | [SharedDictionary](SharedDictionary.md) |
| [5](https://www.rfc-editor.org/rfc/rfc9841.html#section-5) | Dictionary writer readback | [`Shared.File.roundtrip`](../RCompress/Formats/Shared/Dictionary.lean) | [SharedDictionary](SharedDictionary.md) |
| [6](https://www.rfc-editor.org/rfc/rfc9841.html#section-6) | Large-window encoding and ordinary overlap of exponent ranges | [`Brotli.window_read`](../RCompress/Formats/Brotli/Header.lean) | [BrotliStreams](BrotliStreams.md) |
| [7](https://www.rfc-editor.org/rfc/rfc9841.html#section-7) | Shared dictionary and stream composition | [`Shared.decompress_iff`](../RCompress/Formats/Shared/Stream.lean) | [SharedDictionary](SharedDictionary.md) |
| [7](https://www.rfc-editor.org/rfc/rfc9841.html#section-7) | Split-reference construction under stated bounds | [`Shared.Split.roundtrip`](../RCompress/Formats/Shared/Compatibility.lean) | [SharedSplit](SharedSplit.md) |
| [8.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.1) | Opposing interpretations of the footer bit | [`Container.incompatible`](../RCompress/Formats/Container/Frame.lean) | [ContainerWire](ContainerWire.md) |
| [8.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2) | Chunk-length and syntax relation | [`Container.Chunk.parser_iff`](../RCompress/Formats/Container/Chunk.lean) | [ContainerWire](ContainerWire.md) |
| [8.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2) | Resolution of dictionary references | [`Container.Assembly.get_iff`](../RCompress/Formats/Container/Assembly.lean) | [ContainerSources](ContainerSources.md) |
| [8.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2) | Continuation and declared delivery count | [`Container.Channel.advance_iff`](../RCompress/Formats/Container/Channel.lean) | [ContainerExecution](ContainerExecution.md) |
| [8.3](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.3) | Metadata grammar under the selected role | [`Container.Metadata.parse_iff`](../RCompress/Formats/Container/Metadata.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.1) | Padding and complete chunk body grammar | [`Container.Piece.parse_iff`](../RCompress/Formats/Container/Piece.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.2) | Signed 64-bit modification time | [`Container.MetaField.time_roundtrip`](../RCompress/Formats/Container/Metadata.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.3](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.3) | Resource checksum under an explicit key policy | [`Container.matches_iff`](../RCompress/Formats/Container/Checksum.lean) | [Highway](Highway.md) |
| [8.4.3](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.3) | Keyed digest arithmetic and grouping | [`Highway.digest_iff`](../RCompress/Checksum/Highway/Stream.lean) | [Highway](Highway.md) |
| [8.4.4](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.4) | Multipart construction from a complete stream and a valid cut | [`Container.Two.roundtrip`](../RCompress/Formats/Container/Earliest.lean) | [ContainerExecution](ContainerExecution.md) |
| [8.4.5](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.5) | Component and metadata effects | [`Container.Collection.add_iff`](../RCompress/Formats/Container/Collect.lean) | [ContainerSources](ContainerSources.md) |
| [8.4.6](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.6) | Finalization of multipart extraction | [`Container.extract_iff`](../RCompress/Formats/Container/Archive.lean) | [ContainerExecution](ContainerExecution.md) |
| [8.4.7](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.7) | Role and tag restrictions | [`Container.Kind.valid`](../RCompress/Formats/Container/Header.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.8) | Global metadata interpretation | [`Container.Metadata.parse_iff`](../RCompress/Formats/Container/Metadata.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.9](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.9) | Ordered repeat-series consistency | [`Container.Repeats.ready_iff`](../RCompress/Algorithms/RepeatMask.lean) | [ContainerSources](ContainerSources.md) |
| [8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10) | Exact ordered central directory | [`Container.directory_iff`](../RCompress/Formats/Container/DirectoryCheck.lean) | [ContainerLayout](ContainerLayout.md) |
| [8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11) | Reversed file size and directory pointer | [`Container.Footer.parse_iff`](../RCompress/Formats/Container/Directory.lean) | [ContainerWire](ContainerWire.md) |
| [8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12) | Layout under the selected closing profile | [`Container.layout_iff`](../RCompress/Formats/Container/Layout.lean) | [ContainerLayout](ContainerLayout.md) |
| [8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8) | Layout construction under explicit readiness hypotheses | [`Container.Builder.roundtrip`](../RCompress/Formats/Container/Builder.lean) | [ContainerLayout](ContainerLayout.md) |
| [8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8) | Archive semantics and exact charge | [`Container.exact_credit`](../RCompress/Formats/Container/Credit.lean) | [ContainerExecution](ContainerExecution.md) |
| [8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8) | Stored and selected uniform resource writers | [`Container.Store.encode_roundtrip`](../RCompress/Algorithms/ContainerChoice.lean) | [ContainerExecution](ContainerExecution.md) |
| [7](https://www.rfc-editor.org/rfc/rfc9841.html#section-7) | One rewritten dictionary for a collection of inputs | [`Shared.Group.correct`](../RCompress/Formats/Shared/WriteGroup.lean) | [SharedGroupWriter](SharedGroupWriter.md) |
| [8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10) | Direct lookup under a physical-last layout | [`Container.Access.index_exact`](../RCompress/Formats/Container/IndexLayout.lean) | [ContainerDirectoryJump](ContainerDirectoryJump.md) |
| [8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10) | Indexed listing, exact charge and all encoded payloads | [`Container.Access.effects`](../RCompress/Cost/DirectoryVolume.lean) | [ContainerListing](ContainerListing.md) |
| [8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10) | Extraction under a preliminary cached charge scan | [`Container.Access.Cache.exact`](../RCompress/Algorithms/DirectoryStream.lean) | [ContainerChargeCache](ContainerChargeCache.md) |
| [8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11) | Complete local recognition from a bounded suffix | [`Container.Footer.indexed`](../RCompress/Algorithms/FooterProbe.lean) | [ContainerFooterIndex](ContainerFooterIndex.md) |
| [8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11) | Minimum suffix length without a footer promise | [`Container.Footer.validates`](../RCompress/Cost/FooterMinimum.lean) | [ContainerFooterMinimum](ContainerFooterMinimum.md) |

# Handoff · Fixed DEFLATE

## Verified boundary

The top-level relation `RCompress.Deflate.FixedStream h out xs` models
one final fixed block, starting at a byte boundary, with supplied history
h, no trailing bytes, and arbitrary unused high bits of the final byte.
The clauses are in [RFC 1951 §§3.1–3.2.6](https://www.rfc-editor.org/rfc/rfc1951.html).
This layer does not claim stored, dynamic or multiple blocks.

- `FixedSymbol` uses four numeric intervals and the mathematical prefix
  relation. `fixed_exact` proves both directions for a widening
  7/8/9-bit reader. Leaves 286 and 287 are present in the alphabet but
  rejected by token parsing. Distance leaves 30 and 31 likewise have
  no valid band.
- `Wire.Band.check` certifies contiguous coverage and that every
  offset fits. The explicit table uses symbol 284 for lengths 227
  through 257 and symbol 285 for 258. Extra value 31 on 284 is outside
  this interpretation. An implementation that accepts it as an alias
  would need a separate compatibility relation. Offset numerals use
  normal integer significance, packed low bit first under §3.1.1.
- `ItemSpec` uses shape and band relations, independently of symbol
  search. `readItem_exact` covers literals, copies and the terminator.
  `BodySpec` composes items. `compressed_iff` connects accepted payloads
  and suffixes to the LZ relation under an output limit. The parser
  allocates at most one token per output credit, plus the end marker.
- `inflateFixed_iff` is soundness and completeness for this boundary.
  `fixed_roundtrip` works with any valid parse, including a dictionary
  history. The greedy and exhaustive encoders specialize this proof.
  Parsing is total. The option result deliberately combines invalid,
  unsupported and resource-exhausted cases in this single-block probe.
- `fixed_ordered` proves that the fixed prices obey the premise of
  `fixed_frontier`. This does not establish monotonicity for a dynamic
  Huffman tree or a parse-dependent price. The bit and history coordinates
  are wire bits and maximum referenced distance. The round coordinate
  charges a literal as one wave and uses the direct scheduler for copies.

## Result and counterexample

`fixed_body_length` proves exact payload accounting with seven bits for
the end marker. `serialized_size` adds three header bits and rounds up
to whole bytes. `optimalFixed_min` proves global byte optimality over all
streams in this grammar, including alternative padding and parse choices.
It makes no statement about the optimal block type or splitting.

`Experiments.fixed_trap` confirms the [greedy counterexample](Oracle.md)
on the actual wire. For bytes 00 00 00 01 00 00 00 00 00, local longest
matching takes 70 bits, yielding `63 60 60 60 04 62 06 06 00`. Exhaustive
parsing needs 62 bits, yielding `63 60 60 60 64 00 01 00`.
`Experiments.fixed_trap_lower` proves that no accepted stream for
these bytes and empty history is shorter than eight bytes.

The reference encoder still pays exhaustive local match search, or
exponential search in optimal mode. Use the oracle for validating
a smaller search or dynamic program. A production candidate should
cache bounded prefix matches, decode through a checked prefix table,
avoid repeated bit reads and process output incrementally. A valid
codebook must prove the `Wire.Alphabet` contract before it can replace
the fixed reader. Whole-input lists and token materialization are
substantial costs excluded from the copy-wave model.

## Reproduction

Run `lake test`. The suite checks all 288 fixed leaves, each legal
distance and each legal length separately, missing history, truncation,
reserved patterns, arbitrary final padding, output budget and literal
coverage. It includes fixed raw payloads from GNU gzip 1.14.

Build `lake build Vectors`. The fixture runner uses binary stdin and
stdout. `fixed-encode` is greedy, `fixed-optimal` is limited to 12 input
bytes in the runner, and `fixed-decode N` takes an output limit.
The library theorems have no 12-byte restriction.

The following checks one raw vector both ways without implementing a
second codec. Run from the repository root in Bash. A timestamp-free
gzip header is ten bytes and its trailer is eight.

```bash
set -euo pipefail
mkdir -p .research-cache/vectors
cd .research-cache/vectors
printf '\000\000\000\001\000\000\000\000\000' > trap
gzip -n -c < trap > trap.gz
head -c -8 trap.gz | tail -c +11 > trap.ref
../../.lake/build/bin/Vectors fixed-decode 512 < trap.ref | cmp - trap
../../.lake/build/bin/Vectors fixed-optimal < trap | cmp - trap.ref
{ head -c 10 trap.gz
  ../../.lake/build/bin/Vectors fixed-encode < trap
  tail -c 8 trap.gz
} | gzip -dc | cmp - trap
```

The bidirectional checks passed for the trap, A, `hello hello hello`
with a newline, ABC repeated four times, abcdefghijklmnopqrs repeated
18 times and 259 zero bytes. The last two exercise nontrivial offset
bits and the maximum legal match length. Distinct valid encoders need
not select identical token streams.

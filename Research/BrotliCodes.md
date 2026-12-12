# Handoff · Brotli prefix descriptions

The [RFC 7932 §3](https://www.rfc-editor.org/rfc/rfc7932.html) grammar
uses the shared [canonical-code proofs](PrefixCodes.md). The namespace
is `RCompress.Brotli`. A separate `Code.single` emits a symbol with zero
input bits. Never use bit consumption alone to justify repetition of
this production. Regular codes use positive-length canonical words.

`Wire.Grammar` pairs a language on finite bit lists with a reader.
Sequential composition existentially splits the accepted prefix. The
reader instead advances a cursor in order. `Grammar.correct` proves
both directions and preservation of the suffix. Pure productions
consume the empty prefix, while failure accepts no words. The proof
is compositional. It does not validate a transcription choice shared
by a production and its parser. The explicit data rules, independent
vectors and downstream refinements remain important.

## Construction

Simple descriptions reject duplicate and out-of-alphabet identifiers.
Use the transmission order to choose lengths and numerical order to
assign equal-length codes. A fourth symbol requires the tree-select
bit. `simple_read` and `read_simple` prove the inverse for successful
book construction.

Complex descriptions omit up to three initial code-length entries,
using HSKIP values 0, 2 or 3. A complete code-length tree exhausts
32 scaled slots. A single nonzero entry must run through the entire
alphabet and yields a zero-bit code. Widths are then decoded through
32,768 slots. `widths_valid` proves the declared count bound, exact
charge and maximum width on success. `prefix_limited` bounds every
active symbol returned by the resulting reader. Width-zero entries
omitted after completion stay absent.

## Cumulative run coding

Repeated 16 and 17 modify the previous run. Only the increment is
appended. A zero width preserves the last nonzero width, initially
eight. `positive` and `replaces` prove the increment is positive and
recovers the new count. This includes three or more consecutive repeat
commands as clarified by
[erratum 5948](https://www.rfc-editor.org/rfc/inline-errata/rfc7932.html).

For one run of n ≥ 3 with radix r = 4 or 8, emit the digit n−3 if
n ≤ r+2. Otherwise recover the prior count ⌊(n−3)/r⌋+2 and append
digit (n−3) mod r after recursively encoding that count. `digits_spec`
and `Digits.unique` prove existence and uniqueness within a single
unbroken run of this type. `Digits.depth` bounds digit count by the
logarithm of the run length. Alternatives that interrupt repetitions
with direct widths require a separate price comparison.

`uniformHeader` uses a singleton code-length alphabet containing 16,
then four radix-four digits to establish all 256 literal widths as
eight. `uniform_size` proves the 42-bit size. `lake test` validates
every literal, the missing 256th slot, every truncation of that
description, simple permutations and digit reconstructions for 3
through 704 in both radices.

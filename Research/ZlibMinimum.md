# Minimum zlib opening states and folded FCHECK

## Observation interface

Read a single [RFC 1950 §2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2)
opening from a byte sequence. Success returns the window exponent,
whether to use a preset and the exact untouched suffix. The compression
level hint does not affect this interface. A preset, when supplied,
is fixed for a parser instance. Its identifier and the actual
dictionary bytes are configuration, outside the suspension state.
A missing dictionary must reject FDICT. An incorrect identifier
must also reject. The [original opening scanner](HeaderScans.md)
supplies the independent result function.

[DirectId](../RCompress/Formats/Zlib/DirectId.lean) and
[DirectHeader](../RCompress/Formats/Zlib/DirectHeader.lean) compare
each arriving identifier byte with the corresponding big-endian byte
of the precomputed Adler-32. A mismatch can stop the scan immediately.
The current index replaces the accumulated identifier prefix. Neither
the compression hint nor a partial identifier is needed after dispatch.
A successful opening consumes two bytes without FDICT and six with
FDICT. The count of transitions excludes computing the preset checksum.
For a large dictionary, cache that checksum per dictionary and retain
the original full-content identity before applying the history window.

## Reachability and minimum state

The model is a deterministic [byte scanner](../RCompress/Core/ByteScan.lean).
It can accept, reject or wait with an explicit state. It cannot replay
the already consumed prefix from outside the checkpoint. An implicit
phase, position counter or mutable external table would count as
additional state if it affected the next read.

| Waiting for | Values with dictionary | Values without |
|---|---:|---:|
| CMF | 1 | 1 |
| FLG, retaining one of eight window exponents | 8 | 8 |
| DICTID, retaining exponent and one of four byte positions | 32 | 0 |
| Total | 41 | 9 |
| Minimum fixed-width state | 6 bits | 4 bits |

[Residuals](../RCompress/Core/Residuals.lean) proves the general
lower bound. Each witness prefix cannot yet succeed but has a
successful continuation. An equivalent scanner must therefore be
waiting after it. If two such states were equal, all continuations
would give the same result. A separating continuation forces
distinct states.

[Continuation](../RCompress/Formats/Zlib/Continuation.lean) builds
the actual prefixes. An empty prefix needs both header bytes.
After each possible CMF, a legal FLG without a dictionary completes
in one byte and reports that exponent. That separates the initial
state and all flag states. Identifier states require a preset result,
so they cannot be equivalent to those earlier states. The remaining
suffix of the expected identifier completes an identifier state
exactly. Its length distinguishes the progress index, and the
returned exponent distinguishes equal progress for different windows.
This remains true if all four identifier bytes are equal.

[ZlibMinimum](../RCompress/Formats/Zlib/ZlibMinimum.lean) applies the
argument to every fixed supplied dictionary. [Bare](../RCompress/Formats/Zlib/Bare.lean)
removes the unreachable identifier stages without a dictionary and
proves the corresponding smaller minimum. [ZlibCodes](../RCompress/Formats/Zlib/ZlibCodes.lean)
gives reversible 6-bit and 4-bit encodings. Zero means waiting for CMF.
Ranks 1+e mean waiting for FLG with exponent e. Ranks 9+e+8i
mean waiting for identifier byte i. Reject unused ranks.

These are behavioral bounds for the specified interface. The earlier
29-bit number describes the entire declared nested state type, which
includes combinations the equivalent direct reader never needs.
The bounds do not apply automatically to a reader that also reports
the hint, defers the dictionary decision, requests a dictionary from
the caller, or only tests eventual membership in a complete stream.

## A different formulation of FCHECK

Let e be CINFO in [0,7] and b the unsigned FLG byte. Define
u = (b mod 32) + floor(b/32) and r = 29−4e.
For CMF = 16e+8, the divisibility rule is equivalent to

```text
u = r  or  u = r + 31.
```

Indeed 256 is congruent to 8 and 32 to 1 modulo 31. The original
expression reduces to 4e+2+u, and u ranges from 0 through 38.
Only the multiples 31 and 62 are possible. For any given flag byte
there is at most one valid exponent. The [inverse](../RCompress/Formats/Zlib/FoldedFlags.lean)
returns (29−u)/4 for u ≤ 29 with residue 1 modulo 4, (60−u)/4
for u = 32 or 36, and sentinel 8 otherwise.

| Method | Model storage for the test | Online operation structure |
|---|---:|---|
| Divisibility | 0 | Combine two bytes and reduce modulo 31 |
| Folded | 0 | Split b, sum the parts, compare against two residues |
| Full inverse | 256 entries | Direct b lookup and comparison with e |
| Folded inverse | 39 entries | Split and add, index by u, compare with e |
| Packed inverse | 20 bytes | Address u/2, select one nibble, compare with e |

The explicit packed array is a Lean array of bytes. The other two
table forms use logical natural-number entries. The packed case
stores even keys in the low nibble. All methods have a proof of
identical scanner behavior. This comparison leaves table traffic,
modulus lowering, footprint and instruction scheduling separate.
The folded table uses fewer entries than the full one but pays for
forming the key. Neither a table nor a particular formula is a
universal winner.

## Counterexample to a single canonical check value

[FlagAliases](../RCompress/Formats/Zlib/FlagAliases.lean) proves there
are exactly 66 accepted CMF/FLG pairs, including 34 with FDICT.
The five-bit check has 32 values for a modulus of 31. The values
0 and 31 both work in exactly two combinations.

| CMF | FLEVEL | FDICT | Accepted FLG bytes |
|---|---:|---:|---|
| 0x68 | 2 | 1 | 0xa0, 0xbf |
| 0x78 | 0 | 1 | 0x20, 0x3f |

Recomputing a single canonical flag and requiring byte equality
loses valid streams. Keep the divisibility rule or a proved
equivalent test in a future reader. Writers can still use the
canonical representative.

## Evidence

[Checks](../Checks/ZlibStates.lean) exercise all 65,536 pairs with
and without a dictionary, all four positions and all 256 replacement
bytes for each of the 34 dictionary forms, every numeric checkpoint
value, and the pairwise distinctions for three constant identifiers.
[FlagStudy](../FlagStudy.lean) emits the [full pair table](Data/FlagPairs.csv)
and optional [formally valid streams](../RCompress/Experiments/FlagVectors.lean).
Their stored payload isolates wrapper interpretation. Installed
zlib 1.3.2 accepted all 66, including both aliases. The command
below uses the standard Python binding solely to invoke the external
reference decoder on Lean-generated data. No algorithm or benchmark
is implemented in that binding.

```bash
set -euo pipefail
lake build
lake test
lake exe FlagStudy .research-cache/flags | cmp - Research/Data/FlagPairs.csv
cd .research-cache/flags
python3 -c 'import zlib; print(zlib.ZLIB_RUNTIME_VERSION)'
for input in *.zz; do
  python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open("preset.bin","rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' < "$input" | cmp - message.bin
done
```

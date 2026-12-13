# Handoff · Dynamic DEFLATE and optimal width runs

## Verified grammar

The namespace is `RCompress.Deflate.Dynamic`. Follow
[RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html).
`meta_iff` covers the three counts and the permuted three-bit
code-length alphabet. `RunSpec` expresses all four productions.
`widths_iff` accounts for the exact expanded length and residual bits.
It rejects attempting code 16 without a preceding width and rejects
overruns. A zero is a valid previous width. Decode the combined vector
once and split after the literal/length count.

`header_iff` composes the width and codebook constraints. At most 286
literal/length and 32 distance widths can appear. The end marker must be
active. Distance symbols 30 and 31 cannot appear in actual matches.
`payload_iff` links the resulting books to the independent body
and replay semantics with the caller's output limit.

The default `complete` profile requires a full code-length tree
and full data trees except for the single active one-bit code and
absent-distance cases. An all-zero distance vector cannot produce a
distance symbol. The explicit `canonical` profile investigates the
broader prefix-free interpretation under Kraft capacity. Comparisons
must report the profile. The encoder uses the default and emits no
reserved distance lengths. The range from code 284 excludes the unused
extra pattern described in the [fixed-block interpretation](Fixed.md).

## Exact header optimization

The coding of a width vector is a DAG over consumed positions. At a
given position the preceding width is fixed independently of the
choice of path. The previous symbol's *encoding* is irrelevant.
There are exactly 156 possible command/extra pairs before considering
the supplied alphabet and previous width. Enumerate them, test the
target prefix and attach the best suffix after the consumed run.
A missing suffix has no feasible representation. The base case uses
zero bits for the empty vector. No artificial infinite-cost sentinel
is required.

`DP.Ready.atRun` proves the suffix lookup has the right predecessor.
`DP.exact` proves soundness and optimality against every legal
`Widths` derivation for the specified alphabet. `write_best` extends
the comparison across the supplied tree menu, including count and
tree-description overhead. `write_exists` proves a direct encoding
is always available for legal data books and count ranges.
The finite three-book menu does not imply global optimality over
every possible code-length tree or every possible parse.

For N widths, one tree requires N rows and at most 156 command trials
per row. A trial inspects at most 138 target elements. The baseline
uses lists, copies candidate bit prefixes and repeatedly takes
lengths. For a future implementation store costs and backpointers
instead. A 139-cell rolling cost buffer suffices if traceback storage
is separate. Charge tree construction and any recomputation during
traceback. The compressed-block limit of 318 widths makes exhaustive
choice per row practical as a reference.

## Findings

Under the repeat-favoring alphabet, code 18 costs two code bits plus
seven extra bits, code 16 costs two plus two and a direct zero costs
six. On 139 zeros the longest first run leaves one literal zero, costing
15 bits. Emit 136 instead, then repeat the preceding zero three times.
This costs 13. `Experiments.Headers.zero_split` proves both valid
descriptions and their lengths. The executable optimum is 13 bits.

The menu uses three complete assignments in transmitted order.
Direct-only uses zero for the first three widths and four thereafter.
Repeat-favoring uses two then six. The balanced book assigns four to
the first thirteen entries and five to the last six.

| Alphabet pair | Direct-only | Repeat-favoring | Balanced |
|---|---:|---:|---:|
| 286 LL and 30 distance symbols, all present | 1335 | 313 | 409 |
| 255 absent LL symbols, four consecutive one-bit widths | 1107 | 99 | 104 |

Numbers are dynamic header bits including 14 count bits and 57
code-length tree bits. They exclude the block tag, body and end padding.
The second example admits a single code-16 run crossing the split.
Its complete empty block is `05 e1 25 d9 b6 6d db b6 6d a7 ee 3f 42`.
GNU gzip 1.14 accepted it and the five dense examples for empty, A,
the greedy trap, repeated hello and ABC repeated four times.

Run `lake test` for the count, cost, prefix, truncation, previous-width
and malformed-tree checks. `Vectors dynamic-encode` emits a dense raw
block. `Vectors cross-empty` emits the cross-boundary example. Use the
[gzip payload comparison](Fixed.md#reproduction) with those commands.
The dense alphabet is a coverage baseline. Its overhead can dominate
short inputs, so compare stored and fixed blocks before choosing one.

## Extremal descriptions

The [incremental parser](DeflateMachine.md) proves a 2,297-bit maximum and records a difference with the external readers when 32 distance lengths are declared.

# Adler-32 from prefix states

## A whole copy as two sums

Use the [RFC 1950](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2)
pair (A,B) with initial value (1,0) and modulus P = 65521.
As in the [CRC study](CRCCopy.md), let i count prior bytes,
d be a positive distance into that history and n the length
of the copy or of the requested prefix. Set q = ⌊n/d⌋ and
r = n mod d. Obtain three prefix checksum states

    p = C(i−d),  s = C(i),  y = C(i−d+r).

Write Δ = s−p componentwise modulo P. The state after
the copy is

    A = y.A + (q+1) Δ.A
    B = y.B + (q+1) Δ.B + W Δ.A
    W = r(q+1) + d q(q+1)/2 = (q+1)(n+r)/2.

Reduce both components modulo P. The factor of two in W
is divided out in the integers. `Adler.expression` proves the
equality and evenness. It is unsafe to replace the division
by an early truncation of either factor.

The first traversal of the d-byte period takes p to s.
Each subsequent traversal contributes the same Δ.A. Every
prior such increment affects the second sum once per byte.
The q additional full periods contribute a triangular number
of those cross terms. Each of the r final bytes sees all q+1
increments. `allCycles` and `residual` prove these identities
in unreduced arithmetic. `delta` and `normalized` permit
prefix states already reduced modulo P. `Adler.exact` proves
the [prefix query interface](../RCompress/Checksum/PrefixLaw.lean)
for arbitrary valid byte sequences.

Once the three states are available, the new state costs
constant work under a bounded-word model. `updateWord`
uses one quotient in its general path and derives r by
subtraction. For n < d it uses count one and W = n directly.
Three products in the multiply-add step compute the two new
components. Multiplication by one can be elided. The two
reductions are independent. Acquiring prefix positions can
itself require the remainder. Share that computation in a
port. Keeping an entire table of prefix pairs costs space.
A per-byte checksum remains a sensible baseline when these
states are expensive to obtain.

## Width proof and counterexample

For the DEFLATE domain n ≤ 258, q+r ≤ n.
`moment_le` proves W ≤ n(n+1)/2 ≤ 33411. Hence for
**any reduced inputs**, including unrelated tuples, both
unreduced update components fit in unsigned 32 bits
(`wordLimit`). `difference` avoids a negative intermediate by
adding P when necessary.

There is a stronger restriction on genuine states.
Δ.A is the sum of d bytes reduced modulo P, so
Δ.A ≤ 255d (`smallDelta`). Since r < d, r(q+1) ≤ n.
Also d q(q+1) Δ.A / 2 ≤ 255 n² because q(q+1)/2 ≤ q²
and dq ≤ n. `actual` uses these bounds to prove A < 2^25
and B < 2^26 before reduction. The proofs make no claim
that these two upper bounds are sharp.

Split x at bit 16. Replace it by

    (x mod 65536) + 15 floor(x/65536).

This preserves the remainder modulo P. Below 2^26 the result
is less than 2P, so one conditional subtraction suffices.
For a general 32-bit input, two folds and one conditional
subtraction suffice. `lowHigh_eq`, `minusP_eq` and `madd_eq`
verify the `UInt32` implementation of the split, subtraction and
multiply-add. Positions, quotient formation and guarded state
differences use naturals. `verified` gives the same prefix law
for either implementation. For n > 258 the executable uses the
unbounded mathematical formula.

`invalidShortcut` rejects a tempting generalization. Let the
residual state be zero and the reduced difference be
(65520,65520) with d = 1 and n = 258. The raw second sum
is 2206058400, larger than a signed 32-bit maximum.
One fold and adjustment give 490498 while the correct
remainder is 31851. This tuple cannot come from a one-byte
period. Require the source-state invariant or use the general
two-fold path.

## Removing a dictionary contribution

A zlib stream can refer to prior dictionary bytes through
FDICT. Its four-byte DICTID is computed over the full supplied
dictionary, including any prefix outside the retained window.
Only actual output enters the final checksum.

For a prefix with state s and extension of length n with
combined state z, let δ = z−s modulo P. The state of the
extension alone, starting at (1,0), is

    (1+δ.A, δ.B + (n mod P) ((1−s.A) mod P)) mod P.

`restore` proves this for any decomposition. `liveProduct`
bounds the correction product by 65520². The additional reduced
second component is at most 65520. Keep applications of the
shortcut separate from the dictionary's own identifier.

`Zlib.Symbolic.collect` scans the prefix as three successive
slices with a common checksum state. It obtains the state s
and the combined state without building the copy. This costs
one checksum pass over the prefix and further linear list
traversals in this prototype. `noSeed` emits a stored prefix
then a fixed-code copy, using the combined checksum directly.
`useSeed` emits only the copy, with s as the dictionary
identifier and the reset state as the trailer.

Both require 1 ≤ d ≤ min(32768, prefix length) and
3 ≤ n ≤ 258. The ordinary writer permits up to 65535
prefix bytes in its one stored block. The preset variant
has no such length restriction. If t is the fixed copy
price, set K = ⌊(t+17)/8⌋. This includes the three header
bits, seven end-of-block bits and upward byte rounding.
`price`, `measured` and `roundtrip` prove the following.

| Form | Exact stream bytes | Output bytes |
|---|---|---|
| Ordinary | 11 + prefix length + K | prefix length + n |
| Preset | 10 + K | n |

K ranges from 3 to 6. The preset variant therefore uses
13…16 bytes **excluding distribution of the dictionary**.
The two forms have different output contracts. Account for
the complete dictionary when comparing cold-start sizes.
Decoder success on the matching inputs is equivalent to
sufficient output credit.

## Evidence and reproduction

The scalar oracle generates bytes by appending from a
growing buffer. It updates two independent checksum folds
with and without the prefix. All 67338 pairs with d from
1 through 258 and n from 0 through 260 agreed with the
three schedules and with prefix removal. Sixteen additional
cases exercise long copies, including 131072 bytes and
a full checksum modulus. The word loop checks 655360
reductions by varying every low half and selected high
halves across the fold boundaries.

All [20 zlib vectors](Data/AdlerCopies.csv) round-tripped.
The 11 preset vectors were also decoded by zlib 1.3.2 via
its Python binding. pigz 2.8 decoded the nine ordinary
vectors and independently regenerated matching trailers
for all 20 outputs. The largest preset has 98017 bytes.
Controls include missing and changed presets, changed
trailer, insufficient output credit and invalid field ranges.

```bash
set -euo pipefail
lake build AdlerStudy Pipe
lake exe AdlerStudy --oracle | grep '67338 prefix cuts, 16 extended copies, 655360 reductions'
lake exe AdlerStudy --vectors .lake/adler-copies | cmp - Research/Data/AdlerCopies.csv
for f in .lake/adler-copies/*.zz
do
  key=${f%.zz}
  if test -f "$key.dict"
  then
    .lake/build/bin/Pipe zlib 3 66000 "$key.dict" < "$f" | cmp - "$key.bin"
  else
    .lake/build/bin/Pipe zlib 257 66000 < "$f" | cmp - "$key.bin"
  fi
done
set -euo pipefail
r=.lake/adler-copies
for wire in "$r"/*.zz
do
  key=${wire%.zz}
  if test -f "$key.dict"
  then
    python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' "$key.dict" < "$wire" | cmp - "$key.bin"
  else
    pigz -dc < "$wire" | cmp - "$key.bin"
  fi
  pigz -nz -c < "$key.bin" | tail -c 4 | cmp - <(tail -c 4 "$wire")
  echo "$key"
done
```

## Handoff

Handle byte positions as prefix lengths. The residue endpoint
is i−d+r, so r = 0 reads the same state as the source start.
Obtain all states from the same history and origin. Compute
the complete dictionary ID before discarding its old bytes.
Use unsigned multiply-adds and perform the indicated folds.
Reset for the data trailer only. Directly writing the combined
second sum after a dictionary would include its prefix effect.
For one-off short queries compare to the existing batched
checksum path. A proven reduction in reads or intermediate
width needs separate hardware evaluation.

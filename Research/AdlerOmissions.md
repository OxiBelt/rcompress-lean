# Omit three dictionary values using the transmitted identifier

The [minimum history study](HistoryCredit.md) counts a
fixed parse's information when the value list is the only
source of dictionary information. A [rebound zlib stream](ZlibRebind.md)
also supplies a dictionary Adler-32 field. This study changes
the observation model explicitly. The receiver knows the
positions of the missing bytes, all other byte values, the
dictionary length and that one identifier. No use is made
of a message-dependent data trailer or other metadata to
recover the omitted bytes.

## Capacity and a tight placement

For m independent bytes the [earlier lower bound](HistoryCredit.md)
gives 2^(8m) possibilities. With an identifier and b bits
of additional independent side capacity, the number of
distinct pairs is strictly below 2^(32+b). Both Adler
components are below 65521. For exact reconstruction,
8m ≤ b+31. Thus at least m−3 additional **whole bytes**
are necessary when all byte values are possible.
`Recover.atMost`, `withBits` and `withBytes` use the
finite numbering argument. The model charges any other
input-dependent signal as side information. An extra
externally known checksum would require a different bound.

Number positions backwards from zero. Clearing position j
removes value x from the first sum and (j+1)x from the
second. `point` proves this identity for the unreduced
recurrence. `change` lets the receiver subtract the masked
checksum component by component using nonnegative residues.
For positions j, j+i and j+k, values x, y and z, set w = j+1.
The two measurable differences modulo P = 65521 are

    S = x+y+z
    H = wS + iy + kz.

S is below 766 and does not wrap. For 0 < i < k < 256,
the two triples (k−i,0,i) and (0,k,0) have equal sums
and weights. `collision` also handles scaled positions.
Consequently a universally recoverable assignment requires
at least k = 256, or a span of 257 bytes including both
endpoints. When k = 256, an even i fails by halving both
offsets in this example. The theorem `atWidth` proves the
converse. **Every odd i between 1 and 255 works.**
This yields 128 middle choices for a given endpoint pair.
It does not classify all wider layouts.

## Lifting the residue

Set k = 256. Subtract wS from H modulo P. This leaves
the residue of V = iy+256z. The value V can exceed P
but is always less than 2P.

For i = 1, y+256z is an ordinary little-endian pair.
Only residues 0…14 could have two lifts below 65536.
For the high lift z = 255 and y ≥ 241, so S ≥ 496.
The low lift gives S ≤ 269 for such residues. `lift`
proves a single conditional addition suffices. `digits`
then extracts y and z and subtracts both from S.

For a general odd i, use the least possible V at the
measured sum, putting byte mass in the cheapest positions
first. With truncated natural subtraction the minimum is

    F = i min(255, S−255) + 256 max(0,S−510).

For any two triples of equal sum, the sum of the positive
differences in the y and z components is at most 255.
If both increase, x pays for both. If only one increases
the byte range suffices. Their weights are at most 256,
so the weighted difference is at most 65280 < P.
`close` and `band` prove F ≤ V < F+P. Add P to the
residue exactly when it is below F. This recovers V even
though H can wrap multiple times.

Invert i modulo 256. Set t = 257−i, which is even and
congruent to 1−i. The inverse is

    (1+t)(1+t²)(1+t⁴) mod 256.

Multiplying by i gives 1−t⁸ modulo 256, and 256 divides
t⁸. `inverts` and `lowDigit` prove y is V times the
inverse modulo 256. Then z = (V−iy)/256 and x = S−y−z.
`decoded` certifies the result for all byte triples.
This is constant work for fixed-width inputs.
`factor_bound` keeps the unreduced inverse product below
2^57. For weights w ≤ 32768, `lookup_bound` gives
wS and the final product below 2^25, and F below 2^17.

## From equations to bytes

`Pattern` includes four cases. Send the full side list
when no value is omitted. A single omission is recovered
from ΔA. For two adjacent omissions use the first two
terms of the special formula. A wide pattern uses the
two endpoints and an odd interior offset. `Pattern.restores`
proves that clearing the specified values, leaving the
other bytes intact and applying the formula recovers the
whole original dictionary. This requires all positions in
range and exact correspondence between the known bytes
and the original data. The computation does not decompress
the message. The list prototype still scans the masked
dictionary to compute its two sums. Each fixed-position
edit can also traverse a list. A port can combine masking
and accumulation in one pass over an array.

## Reproducible evidence

`OmitStudy` checks 32385 assignments of the two offsets with
span shorter than 257. It independently classifies the 255
middle positions at span 257 by enumerating possible byte
differences at equal sum. Order the triples to make Δz
positive. For each Δz = 1…255 test every Δy from −255 to
255−Δz for zero weighted difference modulo P. Equal z
alone cannot hide a nonzero middle difference in this range.
Every classification agreed with the parity test.

The general runner tested 8388608 triples across the 128 odd
offsets, every y and z, and a varying x. The exhaustive
comparison at i = 1 and w = 12345 tested all 16777216
triples with both formulas. The [96 byte-list vectors](Data/AdlerOmissions.csv)
cover lengths through 32768, four middle offsets, both
lifts including V = 65521 and V = 65535, and all pattern
families.

```bash
set -euo pipefail
lake build OmitStudy
lake exe OmitStudy --oracle | grep '32385 short spans, 128 odd offsets, 8388608 recovered triples'
lake exe OmitStudy --vectors | cmp - Research/Data/AdlerOmissions.csv
lake exe OmitStudy --full
```

## Handoff and limits

This is a three-byte saving at best for a single identifier
in the stated model. Account for the additional selection,
masking and recovery work. Keep the position convention
fixed. Derive which values are omitted from already shared
information or charge the bits used to select them.
Use the recovered dictionary with an ordinary zlib reader.
An identifier used to reconstruct data is not independent
evidence of those same values. The theorems are exact
round trips for a matching sender, without a guarantee
of detecting every change to either input.

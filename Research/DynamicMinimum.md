# Minimum dynamic DEFLATE block lengths

How early can a dynamic block end? This bounds the value
of inserting an empty block for [alignment](Splice.md)
and sets a floor for any dynamic coding proposal. The
upper extreme was [2297 header bits](DeflateMachine.md).
Here a *header* starts immediately after BFINAL and BTYPE
and ends after the combined width vector. It excludes
literal, distance and end-of-block codes. A *block* includes
all three control bits and the terminating code. All bounds
below precede final byte rounding.

| Tree rule | Shortest header | Shortest block | All possible (header, end) bit prices at the block minimum |
|---|---:|---:|---|
| Canonical, allowing incomplete trees | 47 | 58 | (47,8) |
| Complete with the stated singleton and zero exceptions | 83 | 90 | (83,4), (84,3), (86,1) |

These are exact for the two interpretations in
[Dynamic](Dynamic.md) of [RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7).
They hold for every admitted tree, including transmitted
unused symbols, arbitrary legal repetitions and 32
transmitted distance widths. Each token adds at least
one bit to the respective block bound. Equality at either
block minimum therefore requires empty output. The price
pairs classify totals. They do not single out a unique
alphabet, grouping or bit string.

## The broad bound

Use h transmitted three-bit metadata widths, B bits of
width commands and an end width e. The header length is
14 + 3h + B. A positive width first appears as a direct
command even if it is later repeated across the alphabet
boundary. Inspection of the prescribed permutation gives
h ≥ 5, 3h+e ≥ 23 and h+2e ≥ 20.

Slot 256 must have a positive width and there must be at
least one more width. Charge two bits against the command
covering this slot and the following suffix. For an
ordinary direct command, one bit must still be available
for the following command. When a positive repeat covers
the slot, at most five earlier entries belong to that
command, which costs at least three bits.
[WidthFloor](../RCompress/Cost/WidthFloor.lean)
proves that with i entries before this distinguished
positive position,

    B ≥ 2
    i ≤ 6(B−2) + 90 floor((B−2)/8).

The first term prices ordinary commands conservatively
at six widths per bit. Each long zero command needs
at least eight bits and can cover up to 138 entries.
At eight bits the additional allowance needed is
138−48 = 90. A first attempt using the average rate
138/8 alone left a spurious 17-bit option. Counting
whole commands rules it out. For i = 256 this gives
B ≥ 18. [HeaderFloor](../RCompress/Cost/HeaderFloor.lean)
combines these facts, including the condition for equality.

## The complete-tree obstruction

For h ≥ 18 the broad command bound with e ≥ 1
already yields 90. For h < 18 write t = 10−floor(h/2).
Every active literal/length or distance width is at least
t, by the metadata order. Here t ≥ 2. A nonempty
complete data tree needs at least K = 2^t leaves
because each contributes at most 2^(−t) to the Kraft
sum. [FloorLeaves](../RCompress/Cost/FloorLeaves.lean)
handles both singleton exceptions. The literal alphabet
is nonempty because of the terminator. The distance
alphabet may be entirely zero.

Summarize the width commands by counts D of direct
positive widths, R of code 16, L of code 18 and Z
of either a direct zero or code 17. Count a repeated
zero in R too. Let N be the combined vector length.
[FloorMeter](../RCompress/Cost/FloorMeter.lean)
and [FloorCensus](../RCompress/Cost/FloorCensus.lean)
prove the following necessary conditions.

- D ≥ 1 and D+6R ≥ K. When h < 8, K ≥ 128.
  Already B ≥ 64 since a repeat costs at least three
  bits for six entries.
- Every command obeys 2N ≤ 5B + 236L when counted
  on its own expansion. Summing over commands preserves
  the bound. For B < 50 and N ≥ 258, L ≥ 2.
- If the distance alphabet is active, D+6R ≥ 2K.
  Otherwise the positive slot at index 256 is followed
  by a zero. When Z = 0 this requires a long zero
  command after the positive slot. The strengthened bound
  is 2×257 + 236 ≤ 5B + 236L. At B < 50 this forces
  L ≥ 3. The proof handles a run straddling the
  literal/distance split, including code 16.

The four categories cannot all use a one-bit code.
[FloorPalette](../RCompress/Cost/FloorPalette.lean)
chooses a cheapest active leaf in each category when
available. The four representative indices are distinct.
[MassSubset](../RCompress/Prefix/MassSubset.lean) bounds
their occupancy by 128 slots at depth seven, including
unavailable categories with zero mass. Relax each command
to its representative’s price. Drop the extra bits for
code 17 but retain the two for 16 and seven for 18.
Start with D+3R+8L+Z. For any three present categories
at least two pay one extra bit per use. If two have
at least two uses, the total extra charge is at least
three. For four categories, all pay at least one extra
bit per use unless there is a one-bit leaf. In that
case the remaining three pay at least one extra bit
per use and two of them pay at least two. See
[FloorRent](../RCompress/Cost/FloorRent.lean) and
[FloorCosts](../RCompress/Cost/FloorCosts.lean).
This argument bounds every prefix code with the stated
capacity. It allows the optimizer to change *all* three
trees simultaneously.

[FloorThreshold](../RCompress/Cost/FloorThreshold.lean)
combines the integer inequalities. With 8 ≤ h < 18 it
suffices to consider B < 50. Larger B already excludes a
minimum. The bounds here need not be exact in every row.

| h | t | Lower bound on B | Header at least | Block at least |
|---|---:|---:|---:|---:|
| 8,9 | 6 | 49 | 87 | 96 |
| 10,11 | 5 | 40 | 84 | 92 |
| 12,13 | 4 | 33 | 83 | 90 |
| 14,15 | 3 | 28 | 84 | 90 |
| 16,17 | 2 | 24 | 86 | 91 |
| 18,19 | 1 | 18 | 86 | 90 |

[CompleteFloor](../RCompress/Cost/CompleteFloor.lean)
proves the global minimum and equality cases from these
inequalities. For the smallest complete header, spending
three fewer header bits than the singleton construction
requires three more end bits.

## Witnesses and replay

[SmallTrees](../RCompress/Experiments/SmallTrees.lean)
constructs all four examples. The broad witness uses
width eight for the terminator and the sole distance
leaf. In the complete singleton case both widths are
one. For width three, activate the final eight slots
of the 257-entry literal tree with width three. For
width four, activate its final sixteen slots with
width four. Use one zero distance entry in both.
[DirectScript](../RCompress/Formats/Deflate/DirectScript.lean)
checks each explicit run program, its symbol availability,
expansion and exact price before the block proof.
The witnesses use zeros to pad the final byte.

| End width | Raw DEFLATE bytes, in hex |
|---:|---|
| 8 | `05 20 80 20 eb eb 00 00` |
| 1 | `05 c0 81 00 00 00 00 00 90 f5 75 00` |
| 3 | `05 40 05 09 00 00 00 ba be 5b 9b 03` |
| 4 | `05 00 03 0d 00 00 ac 7a e6 93 dc 03` |

The [replay data](Data/MinTrees.csv) include a check
against the earlier independent [run optimizer](Dynamic.md)
at each fixed metadata alphabet. The broad reader accepted
all four. The complete reader, GNU gzip 1.14 and pigz 2.8
all accepted exactly the final three. This is evidence
for the importance of the policy distinction, without
resolving the interpretation by majority vote.

```bash
set -eo pipefail
lake build FloorStudy Pipe
lake exe FloorStudy .lake/floors | cmp - Research/Data/MinTrees.csv
for k in 1 3 4
do
  .lake/build/bin/Pipe deflate 1 8 0 < ".lake/floors/$k.raw" | cmp - /dev/null
done
if .lake/build/bin/Pipe deflate 1 8 0 < .lake/floors/8.raw > /dev/null
then
  exit 1
else
  test "$?" -eq 2
fi
.lake/build/bin/FloorStudy .research-cache/dyfloor | cmp - Research/Data/MinTrees.csv
for d in gzip pigz
do
  for k in 1 3 4
  do
    "$d" -dc < ".research-cache/dyfloor/$k.gz" | cmp - /dev/null
    echo "$d end $k OK"
  done
  if "$d" -dc < .research-cache/dyfloor/8.gz >/dev/null
  then
    echo "$d accepted sparse"
  else
    echo "$d rejected sparse"
  fi
done
for f in .research-cache/dyfloor/*.raw
do
  printf '%s ' "$f"
  od -An -tx1 "$f"
done
```

## Handoff

Use these as constant-time impossibility checks on a
candidate price or a final bounded input span. Include the
three opening bits exactly once and apply the correct
policy. An empty fixed block takes ten bits. The broad
dynamic floor already exceeds every alignment cost
achievable with a single empty stored block. For selection
against a fixed parse add the unavoidable per-token
work and extra fields before pruning. A lower price than
a particular dynamic proposal does not exclude other
parses or block boundaries. For byte competitions keep
the incoming phase, rounding rule and tie priority.
On an open stream insufficient input may require another
packet. These are statements about coding length and
legality, with no native performance conclusion.

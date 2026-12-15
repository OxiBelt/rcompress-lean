# Three criteria for inserting the directory

The [shared price pass](ContainerAllPlacements.md) computes minimum
directory spans at all positions. File length, live queue storage
and location of the end of the directory are different objectives.
[PlacementTrade](../RCompress/Formats/Container/PlacementTrade.lean)
relates the following formula directly to observations of the
constructed bytes and the directory reconciliation algorithm.

Let B be the original five-byte prefix and all original encoded
chunks, p the insertion position in those bytes, x the chosen
directory span, and W the shortest base-128 width. Let A and D
be the total lengths of the copied headers on either side.

| Objective to minimize | Formula |
| --- | --- |
| F, complete file bytes | B + x + 3 + W(p) |
| Q, peak unmatched header bytes | max(A,D) |
| R, directory available after byte count | p + x |

The last observation is the length of the file prefix through the
directory. It measures how soon the complete index can be examined.
A reader must still validate later chunks, the footer and resource
effects. Q excludes simultaneous scratch during directory parsing,
storage for the returned resources and any retained backing arrays.
It counts the header copies between chunk transitions. The formula
uses a zero total-size field in the final footer and the actual
directory pointer. It assumes writable original chunks without
another directory or footer. Both flag conventions are supported.

## A comparison shortcut

For p ≤ q the width can grow by at most q−p. This follows one
byte at a time from the varint capacity inequality. The difference
R−F therefore never decreases with position. The Lean statement
uses cross-addition to avoid natural-number underflow. At
positions 127 and 128 the difference can stay equal. For any
two candidate locations in order this implies both of the following.

- If the earlier file is no larger, its directory is available
  no later.
- If the later directory is available no later, its file is
  no larger.

This is a relation between two objectives. It does not imply
that either one is monotone on its own. A selector still needs
to account for Q and ties.

## Evidence and handoff

[OTradeStudy](../OTradeStudy.lean) materializes all admitted
positions of 18 test inputs. It compares measured and predicted
scores, checks the independent layout reader and examines every
ordered pair of admitted cuts. Of 282 trials, 273 produced files.
All 5,597 pairs respected the inequality. In 3,347 pairs the
earlier file was at most as large. No later directory became
available first on this grid. Zero sentinel minima in the output
are placeholders for inputs with no valid position.

Replay [the table](Data/OTrade.csv) with
`lake exe OTradeStudy | cmp - Research/Data/OTrade.csv`.
Only the experiment builds every candidate. An implementation
can combine the shared spans with a running position and prefix
mass, deriving the other mass from the unshifted total. Use
checked arithmetic for positions, costs and comparisons. No
model here prices random access or promises throughput.

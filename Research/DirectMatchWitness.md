# A concrete fixed DEFLATE frontier loss

## What changes when issues cross tokens

The earlier [distance records](../RCompress/Algorithms/Records.lean)
drop a farther distance when it fails to improve standalone
wave count. The [earlier proof](../RCompress/Algorithms/Pruning.lean)
is for a sum of isolated charges with a separate maximum distance.
It remains valid for that objective. Applying it to the direct
cross-token objective changes the answer.

At width four take the source

    00 01 00 01 00 00 01 00

with no preset. After the first five literals, the final three
bytes are available at both distances 3 and 5. Either isolated
match fits one issue, so only distance 3 survives the old rule.
One lane is already occupied. Distance 5 can fit all three
remaining bytes into that issue. Distance 3 cannot. The two
parses cost 63 and 62 fixed-block bits respectively, including
the three header bits and seven end bits. Their issue counts
are two and three.

## Complete trace and actual wire

[MatchWitness](../RCompress/Algorithms/Waves/MatchWitness.lean) computes the unrestricted price projection and the
restricted projection in the kernel. The unrestricted efficient
pairs are (63,2) and (50,3). Standalone pruning gives (74,2)
and (50,3). The difference at the two-issue ceiling is eleven
bits, or eight versus ten serialized bytes after rounding.
`Flat.computed` connects the projection to independent program
and schedule attainment. `full` proves global efficiency for
this fixed charge model. `wire` proves the selected 63-bit
block decodes back to the same eight input bytes.

[PExistingStudy](../PExistingStudy.lean) enumerates all binary strings through length ten at
widths two through eight. Of 14,329 controls, 74 lose a joint
point and none loses the minimum number of bits alone.
Reproduce [PExisting](Data/PExisting.csv) with `lake exe PExistingStudy | cmp - Research/Data/PExisting.csv`. This is a regression vector for
encoder search criteria. It does not compare host runtimes.

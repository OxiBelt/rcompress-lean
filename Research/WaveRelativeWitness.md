# A pair that needs the oldest permitted lookup

## Construction

Let a = 2^j and suppose 2a < W. Start with a one-byte preset
containing 65. The first 2a operations copy at distance one,
except that one version replaces operation two with a literal
65. Fill any space through W−1 with literal 65. At W copy at
distance W−2a. Both programs produce the same W bytes.

In [RelativeWitness](../RCompress/Algorithms/Waves/RelativeWitness.lean) the first a predecessors of W lead to a+1 in both
versions. Thus the age queried to double that jump is W−a−1,
the oldest [permitted age](WaveRollingLimits.md). Following
the other a predecessors leads to position one if the chain
is intact, and to zero if it is cut by the literal. Earlier
positions have already resolved at this depth. The full issue
is legal only in the cut version. Starting one byte later
suffices in the other.

This refutes dropping the oldest lookup and replacing it
unconditionally by the saturated value. It does not establish
an information lower bound for all algorithms. Another data
structure could carry the required summary elsewhere. The
construction is at the byte-operation level. A specific codec's
minimum match length can restrict which programs its encoder
can generate.

## Checks and transfer

[WAgeStudy](../WAgeStudy.lean) generates both traces at 80 eligible width and depth
pairs. It verifies the reference output, addresses, earliest
cut and actual gather decision. At W = 64, j = 4, reading the
47th preceding cell is necessary for this recurrence.
Reproduce [WAge](Data/WAge.csv) with `lake exe WAgeStudy | cmp - Research/Data/WAge.csv`. If the slot about to be overwritten
also holds this oldest cell, read it before updating the ring.

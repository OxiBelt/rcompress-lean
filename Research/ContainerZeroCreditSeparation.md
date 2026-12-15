# Make the directory lower bound independent of visible content

A layout-only witness might fail execution even with its
own directory. [EmptySeparation](../RCompress/Formats/Container/EmptySeparation.lean)
rules this out for the [fixed-size family](ContainerDirectorySeparation.md).
The proof covers every supplied resource policy and admissible
set of Brotli tables. The chosen raw pieces require no
external dictionary, continuation or checksum.

Maintain a stopped channel, no partial resource and no
notes. Each one-byte padding chunk preserves these facts.
Each whole raw empty resource performs the successful raw
transition with zero credit, adding exactly one visible empty
string. A directory and final footer preserve the state
conditions. Induction on the piece sequence proves that the
visible result grows by exactly the list of empty resources
in that sequence. Its accounting never needs a positive
allowance.

Combined with structural separation, the following holds
for every pair of equal-length vectors in the stated ranges.

- If the two vectors coincide, extraction at credit zero
  succeeds and yields n empty visible resources.
- If they differ, the structural check fails. There is no
  visible output result.

Thus a lower bound using these completions applies even to
the Boolean question of success. Absolute offsets stored in
the richer returned archive can differ. The visible content
and number of visible resources coincide on all matches.

[LEmptyStudy](../LEmptyStudy.lean) compares the ordinary
reader and the validated packet consumer at the cut before
the directory. For four profiles over six grids each, there
were 23,852 trials and 596 successful cases. Each successful
packet trial also checked zero residual credit. Replay
[the table](Data/LEmpty.csv) with
`lake exe LEmptyStudy | cmp - Research/Data/LEmpty.csv`.

This construction should be retained when evaluating space
controls. A decoded-content limit alone does not price every
directory record and empty resource. Add independent record
charges or arrange to reread the source if a new application
uses a tighter policy.

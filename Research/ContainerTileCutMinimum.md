# How many states does the packet ranker need?

The [reachable catalogue](ContainerTileCutCount.md)
counts states of one implementation. Could another
implementation merge some of them? Fix the convention
and require an answer on every possible suffix,
reporting the exact mixed rank on success and failure
otherwise. [TileCutMinimum](../RCompress/Formats/Container/TileCutMinimum.lean) states this property over arbitrary
byte prefixes independently of the packet state.

## A short separating suffix

Finish the remaining introduction if it is incomplete.
At a tile boundary use no bytes. Inside a resource
supply the missing bytes of the visible empty resource.
Every live state accepts its completion. The number
of bytes still needed is a lower bound because no
transition can reduce it by more than one. Completion
takes at most nine bytes.

If distinct prefixes returned the same successful
rank after appending a common suffix, the mixed
inverse would return two different whole byte
strings for the same code. Right cancellation would
force equality of the prefixes. Thus for two distinct
live prefixes the cheaper of the two completions
separates them. A shorter suffix cannot finish either.
Theorems `distinguishes` and `minimum_suffix` make
this comparison over all suffixes.

## Sharp information bound

All failed prefixes have the same residual since
no suffix can revive them. A single additional state
therefore suffices. Numbering the live points plus
this rejected state yields exactly
55,709,408,628,591,633,562 required states and
66 bits of fixed-width storage. The proof permits
arbitrary work on resumption. The conclusion concerns
the exact rank observable. It would not by itself
establish the same lower bound for a recognizer that
returns only a Boolean or for general container files.

[TMinCutStudy](../TMinCutStudy.lean) checks 57 live prefixes per convention,
evaluating a pool of ten distinct endings. The
6,384 ordered unequal pairs all attain their pool
minimum. A further 114 tests use the permanently
rejected prefix. The shortest ending at the very
start needs all nine introduction bytes.

Replay [TMinCut](Data/TMinCut.csv) with `lake exe TMinCutStudy | cmp - Research/Data/TMinCut.csv`.

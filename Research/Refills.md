# Minimum-call reservoir refill

## Transport contract

A [bit machine](../RCompress/Spec/BitMachine.lean) has a state, a
terminal predicate, an exact partial reader and an independent
relation describing one transition. Every transition consumes at
least one bit, has an upper bound supplied by its source state and
emits at most one value. An accepted trace is a sequence of those
transitions ending in a terminal state. The format-specific layer
must prove agreement with its own grammar. A zero-bit transition
cannot use this interface without an additional termination argument.

The [drain loop](../RCompress/Algorithms/BitDrain.lean) executes
complete transitions until a read fails. After a successful read,
appending more input preserves both the transition and its length.
A failed read can mean missing input. If the current state's upper
bound is already present, no extension can make it succeed. This
gives a three-way public result.

* More returns the output so far, the state and the unconsumed bits.
* Done returns the output and all unused whole bytes. Fewer than
  eight high bits at the end of the final byte are ignored.
* Bad indicates irreversible failure. An impossible prefix may stay
  in More until the bound is reached. Ending the input in More fails
  to produce a complete stream.

[Resume](../RCompress/Pipeline/BitResume.lean) proves exact composition,
including suffixes after completion and stability after rejection.
[ByteDrive](../RCompress/Pipeline/ByteDrive.lean) proves equivalence of
the tail-recursive byte loop and the whole-input specification.
The latter is used for reasoning and can materialize a long bit list.

## Reservoir and work

Suppose the largest transition consumes at most 57 bits. The pending
prefix at a ready cursor has at most 56 bits. After accepting a byte
the reservoir therefore needs at most 64 bits. A new successful read
must use a bit from the new input or the old read would have succeeded.
The residual after that transition is strictly shorter than the new
input alone. By positivity, a refill of k bytes causes at most 8k
successful transitions and at most 8k output values. Charge one
additional failed read to discover that the reader is stalled or
terminal. [ByteBudget](../RCompress/Cost/ByteBudget.lean) proves the
bounds for arbitrary states satisfying the ready invariant.

[PackedRefill](../RCompress/Pipeline/PackedRefill.lean) joins a
numeric prefix and new input. Its packed value fits below 2⁶⁴.
Lean naturals, temporary lists, output aggregation, reader tables
and machine metadata are outside that logical bit count.
[Reached](../RCompress/Cost/Reached.lean) verifies the call count
and staged-byte count against the proof model. The executable
consumes all available whole bytes up to its chosen refill amount.
It never requires waiting for a whole target batch.

## Why the largest fitting refill minimizes calls

Give a call a byte cap C of at least one. At position i the maximal
drain of the first i bytes leaves r(i) unread bits. At any later
position j,

```text
r(j) ≤ r(i) + 8(j−i).
```

This follows by concatenating the old pending bits with the new
input and draining. Consequently the farthest endpoint

```text
F(i) = min(input length, i + min(C, floor((64−r(i))/8)))
```

is nondecreasing at active positions. The total model clamps the
inner amount to at least one for states beyond a permanent stop.
[RefillOracle](../RCompress/Spec/RefillOracle.lean) defines a legal
path independently of this formula. Each refill must start in a
live state, add at least one and at most C bytes, stay within the
input and fit in the reservoir before draining. After q refills
no such path can be farther than the q-fold iterate of F.

[GreedyRefill](../RCompress/Algorithms/GreedyRefill.lean) couples the
actual loop to those iterates until the input is exhausted or an
irreversible success or failure occurs. The last position is a
legal stop and every earlier iterate is active. A schedule stopping
in fewer calls would have to stop at an earlier active position.
This proves minimality in that policy class. The [exhaustive
oracle](../RCompress/Oracle/RefillPaths.lean) enumerates all possible
call counts with multiplicities and proves the optimum is present.
A byte cap of zero in the API is interpreted as one.

## Read-ahead is a separate objective

[Ahead](../RCompress/Cost/Ahead.lean) shows that on success the
reader stages at least the consumed byte count and at most
min(C,8)−1 additional bytes. These bytes are returned. With C = 1
the number of calls is exactly the consumed byte count. The bound
is attained by an empty fixed body followed by a seven-byte suffix
when C = 8. Staging all eight bytes is optimal in calls. Staging just
one also finishes in one call. [TrimRead](../RCompress/Cost/TrimRead.lean)
shows that a known endpoint permits shortening the final read to
reach exactly that endpoint without increasing calls. This last
argument requires knowledge of where the payload ends. It does
not justify reading beyond accessible memory.

## DEFLATE body instance

[LiveBody](../RCompress/Formats/Deflate/LiveBody.lean) instantiates
the machine with known fixed or dynamic alphabets. Each item occupies
1 to 31 bits for fixed coding or 1 to 48 for dynamic coding. Item
traces are equivalent to the existing independent body grammar.
[BodyVectors](../RCompress/Formats/Deflate/BodyVectors.lean) proves
inversion on packed standalone bodies with arbitrary trailing bytes.
A syntactically valid distance may still be outside the available
history. The [replay layer](RollingHistory.md) checks that condition.
This transport experiment starts at the first body bit and pads
at the end marker. In a multi-block DEFLATE stream, padding there
would be wrong unless this is the final block.

## Evidence

[RefillStudy](../RefillStudy.lean) encodes each standalone body,
appends an eight-byte sentinel and checks every decoded token and
every suffix byte. The fixed case uses a fixed-price parse and the
trained case uses one strict reparse at depth 16. The sizes exclude
the block type and any dynamic header. The [corpus data](Data/Refills.csv)
and [synthetic data](Data/RefillsSynthetic.csv) keep separate frontiers
for each body in calls, excess bytes read and peak reservoir size.

| Cap | Fixed calls | Fixed excess | Trained calls | Trained excess |
|---:|---:|---:|---:|---:|
| 1 | 891,519 | 0 | 697,907 | 0 |
| 2 | 445,762 | 5 | 348,956 | 5 |
| 4 | 222,884 | 17 | 174,480 | 13 |
| 6 | 151,866 | 33 | 117,318 | 30 |
| 7 | 140,483 | 32 | 105,269 | 34 |
| 8 | 139,292 | 36 | 104,203 | 26 |

Larger caps need not increase read-ahead. They change alignment
between the calls. On trained ptt5 the eight-byte schedule stages
one excess byte, while the seven-byte schedule stages two.
Peak occupancy reaches 64 bits. No conclusion about native speed
follows from the comparison.

Use [the corpus protocol](Corpus.md) and run from repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe RefillStudy | cmp - Research/Data/RefillsSynthetic.csv
lake exe RefillStudy .research-cache/corpus/*.bin | cmp - Research/Data/Refills.csv
```

The [tests](../Checks/Refills.lean) compare 756 oracle problems
including truncations and modified inputs, every split of six
repeated bytes for all 256 byte values and splits inside fixed and
trained bodies. For transfer, preserve the rule that all available
complete transitions run after each refill. A reader that consumes
only one transition, peeks more bits than are accessible, or hides
unreturned suffix bytes needs its own proof. The optimum here is
for a supplied input span. Network timing and upstream fragmentation
are outside the objective.

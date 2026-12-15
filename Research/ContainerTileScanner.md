# A direct scanner with an exact tile budget

The [reference checkpoint codec](ContainerTileCodec.md)
classifies a general frame and reconstructs canonical
bytes. A specialized path can recognize the same image
without constructing a frame or normalizing the input.
[TileScanner](../RCompress/Formats/Container/TileScanner.lean) first checks the nine-byte introduction, including
the chosen footer convention. Thereafter 00 is padding.
03 02 00 00 and 03 02 00 01 encode the two empty
resource forms. These patterns are disjoint and neither
long form can begin with padding.

## Parametric recognition

`pull` reads at most four bytes. Its two inverse
theorems recover a tile at the front of any remaining
sequence and identify the entire consumed prefix on
every success. `walk` invokes a supplied state update
once per accepted tile and stops on a bad spelling,
update refusal or exhausted budget. An empty suffix
succeeds even at zero budget.

`exact` equates a successful result with existence
of a word of at most the specified number of tiles,
its exact byte spelling and the corresponding successful
monadic fold. There are at most as many tiles as bytes.
With that budget `result` agrees with full reference
recognition followed by the same fold on every input.
The collecting specialization returns exactly the
original word, including all failure cases.

An implementation with a known input length can charge
a constant number of byte tests per tile. The Lean
list path also computes a length. The collector builds
a reversed list and reverses it once. Consumers that
can update in encounter order can drop the list and
the extra traversal. A failed compact scan does not
imply malformed general container syntax.

## Replay

[TScannerStudy](../TScannerStudy.lean) substitutes every possible byte at each of
the nine prefix positions under both conventions.
It enumerates all strings of length zero through six
on six bytes including 0x80 and 0xff. At length six
per convention 243 strings form frames but only
seven are compact histories. Every nonempty accepted
word succeeds with its exact tile count and fails
with one fewer unit of fuel.

Replay [TScanner](Data/TScanner.csv) with `lake exe TScannerStudy | cmp - Research/Data/TScanner.csv`.

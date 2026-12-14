# Adjacent Brotli block types and early rejection

## Compliance correction

[RFC 7932 §2](https://www.rfc-editor.org/rfc/rfc7932#section-2)
requires consecutive blocks **in the same category** to use
different block types. Switching categories does not restart
this rule. [Section 6](https://www.rfc-editor.org/rfc/rfc7932#section-6)
defines the two relative codes and the explicit type codes.
The final count may have a positive remainder.
The model before this change checked the range and count and
required coverage of all types. It missed adjacent repeats
when the final inventory was otherwise complete.

[Switch](../RCompress/Formats/Brotli/Switch.lean) now rejects
a transition to the current type. The literal, insert-and-copy
and distance paths all request types through this common
grammar. Valid data with a single type still has no switching
fields. Choosing the previous type remains legal, provided
it differs from the current type. The separate rule for
implicit distance zero still consumes no distance switch.

[SwitchSemantics](../RCompress/Formats/Brotli/SwitchSemantics.lean)
defines the relation independently as three productions
and expresses the count by its alphabet and band. The
`grammar` and `exact` theorems prove equivalence in both
directions, including the unread suffix. `adjacent` applies
to every successful request at an exhausted count in a
multi-type category. Earlier decoder and pipeline theorems
were rechecked using the corrected common definition.
Historical parent commits retain the former behavior.

## Faster invalid-input path

[SwitchInvariant](../RCompress/Formats/Brotli/SwitchInvariant.lean)
proves that multi-type categories begin with distinct
previous and current types, and that each successful request
preserves this. Previous-type and cyclic successor aliases
therefore always name distinct types from the current one.
Exactly the explicit type tag `current+2` can violate the
adjacency constraint. The alternate `early` reader rejects
that tag before loading the next count. The proof is equality
of the one-shot result on reachable states. The default
grammar retains the direct post-count check.

[SwitchLimit](../RCompress/Cost/SwitchLimit.lean)
shows that no continuation rescues the forbidden tag and
bounds a successfully decoded count field by 39 bits under
the ordinary codebook conditions. The long field exists.
No speedup follows for valid inputs. An implementation
that reports how much of a malformed input it inspected,
or a packet interface that distinguishes failure from a wait,
must check that observable contract separately.

## Evidence

`lake exe SwitchStudy` visits each size from two to 256,
each current type and every tag in its alphabet. Choose
the cyclic predecessor as the previous type. Compare
the direct and early transitions against a separate
arithmetic oracle. The [grid](Data/SwitchGrid.csv)
has 5,691,005 cases and 32,895 repeated types.

[StrictEnvelope](../RCompress/Experiments/StrictEnvelope.lean)
constructs complete streams. Each command inserts an A
and copies two at distance one. Only the selected category
has two types. Its three consecutive blocks have one symbol
each. Write the initial type zero implicitly and then use
two explicit choices. The following four cases are exercised
for each of the three categories.

| Type sequence | Earlier reader | Corrected reader | Reason |
| --- | --- | --- | --- |
| 0,0,0 | Reject | Reject | Missing type one and repeated zero |
| 0,0,1 | Accept | Reject | First switch repeats zero |
| 0,1,0 | Accept | Accept | Nonadjacent reuse |
| 0,1,1 | Accept | Reject | Second switch repeats one |

Compare [prior output](Data/SwitchPrior.csv) and
[corrected output](Data/SwitchCases.csv) from the same
[twelve wires](Data/SwitchVectors.sha256).
The packet driver checks one-byte input in rolling and
staged modes, including quota one and 24-bit staged fields.
Rejected streams may have produced provisional output.

```bash
set -eo pipefail
lake exe SwitchStudy .lake/switches
(cd .lake/switches && sha256sum -c ../../Research/Data/SwitchVectors.sha256)
for f in .lake/switches/*.br
do
  brotli -dc < "$f" | cmp - .lake/switches/expected.bin
done
```

Brotli 1.2.0 produced nine As on all twelve streams.
That implementation observation does not override the
explicit type rule. The wider regression also checks the
44 ordinary [corpus inputs](Corpus.md) and 44 extended or
raw-dictionary inputs. Generate extended inputs with quality 6 and window 25 or
quality 11 and window 30. For the raw-dictionary inputs
use qualities 6 and 11 and the first 16,384 bytes of
Alice as the common dictionary. Decode each using
`Pipe br-shared 65536 1100000`, appending `raw PATH`
for the dictionary inputs. Compare with the original member.

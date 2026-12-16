# Correlations in a live coding state

## More information than separate widths

If the position is i, the literal pool has L bytes and the
suffix has C copies, then i+L+3C ≤ 131,072 in a bounded
block. A delayed state holds a leading literal run p ≤ L.
Its two entropy classes fall in ranges of four and three.
With exactly one copy the previous literal class is fixed
at zero. With no copies the state is raw.

[LayoutFacts](../RCompress/Formats/Zstd/Joint/LayoutFacts.lean) proves these facts by token induction and separately
by induction on a valid expansion. It packages a condition
called `Possible`. This condition allows a superset of the
true states. It already rules out many independent triples
admitted by [mixed-radix fields](ZstdResidualRadix.md).
The filter depends on the minimum match length. Changing
that assumption requires rechecking the inequalities.

## Controls

[ZLayoutStudy](../ZLayoutStudy.lean) walks all token suffixes, including empty ones, for
four small inputs. It sees 5,683 suffixes of 637 paths and
uses the actual source length for an even tighter budget
check. In 2,950 cases the sum i+L+3C equals that length.
Reproduce [ZLayout](Data/ZLayout.csv) with `lake exe ZLayoutStudy | cmp - Research/Data/ZLayout.csv`. A future implementation can
use the zero and one copy cases to derive the sequence
counter instead of storing it alongside the delayed field.

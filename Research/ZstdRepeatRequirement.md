# Reverse constraints for Zstandard repeat history

## A different direction for the repeat state

The [five-history bound](RepeatStates.md) fixes the parse
and then chooses offsets from front to back. The joint parser
instead prices a suffix before knowing its entering repeats.
Tracking every possible preceding triple would require a
large relation. Try representing the accepted histories of
one fixed suffix spelling by a product of three sets, each
either unconstrained or a singleton. Include a separate
empty set for contradictions.

[RepeatRequirement](../RCompress/Formats/Zstd/Reverse/RepeatRequirement.lean) defines this representation and proves that every
present record has a model. The all-open product is true
for every initial history. Equal slots remain distinct
coordinates. This matters for [RFC 8878 §3.1.1.5 with
verified corrections](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html).
The interpretation of the final example row follows the
transition semantics already documented in the forward study.

## Controls

[YCubeStudy](../YCubeStudy.lean) enumerates partial equality records and histories
over domains of sizes one, two, three, five and eight.
It checks the expected m^(3−k) models per pattern with k
bound fields and checks every common default fill.
Reproduce [YCube](Data/YCube.csv) with `lake exe YCubeStudy | cmp - Research/Data/YCube.csv`. This algebra permits zero for
abstract tests. Actual serialized matches will still require
positive distances and available history.

A future representation can use three optional integers and
a validity bit. Keeping a history value of zero separate
from an open field avoids silent changes to the abstract
domain. The key issue is closure under preimages.

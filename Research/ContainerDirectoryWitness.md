# A framed directory witness at every large cap

## Building a complete syntax witness

[DirectoryWitness](../RCompress/Formats/Container/DirectoryWitness.lean) uses the [minimal-row directory](ContainerDirectoryFill.md).
Write m empty raw resources in the clear at offset five. Each occupies
four bytes including its enclosing length. Start the directory at
5 + 4m and use a nine-group spelling of its length n. Emit its body
and a footer with the directory pointer and the unknown-size value
zero. There is no file-size varint overflow claim here. The largest
file is a finite list in the mathematical grammar, and the actual
pointer must fit. A port with a narrower aggregate file limit must
state it separately.

`file` proves the requested bytes and frame relation directly instead
of calling the canonical writer on a noncanonical spelling. `admitted`
proves the cap, including the footer when n is small. `located`
computes the final row addresses. The footer payload has at most
4m+1 bytes. For one or two resources its directory offset has a
one-byte encoding. Otherwise even a nine-group offset gives at most
eleven payload bytes.

## Reproduction

[KWireStudy](../KWireStudy.lean) parses the whole sequence independently. For each convention
it tries every size from 8 through 130 and eleven boundary cases
through 32,768. In [KWire](Data/KWire.csv) the 670 to 671 transition increases
the number of resources and also the footer width. This illustrates
why the footer cost must remain in the accounting. Reproduce with
`lake exe KWireStudy | cmp - Research/Data/KWire.csv`.

The planner uses constant-size arithmetic. Actual byte generation is
linear in m+n, with a four-byte resource step, a 22-byte repeated-row
step and bounded special fields. The executable list builder materializes
the archive and is appropriate for modest vectors. The file proof
alone does not show that its resources are accepted.

# Two successful archives with different visible bytes

## Counterexample

[AddressAlias](../RCompress/Formats/Container/AddressAlias.lean) constructs three whole resources. The first two are hidden
raw strings **AB** and **CD**. Between them place a padding chunk
with 18 payload octets. The visible record has a shared dictionary
reference to resource position 30 and a nine-byte compressed body.
At credit six each archive succeeds and consumes the whole credit.

| Directory | First hidden start | Second hidden start | Visible start | Resolved target | Output |
|---|---:|---:|---:|---|---|
| After source at 53 | 5 | 30 | 36 | second | CD |
| Before source at 5 | 30 | 55 | 61 | first | AB |

The directory insertion moves the first resource by 25 bytes,
exactly to the old position of the second. The rebuilt directory
correctly describes the moved chunks. The copied source field
itself still says 30. The compressed bit stream therefore consults
a different two-byte dictionary. Both outputs have length two.
Checking finalization and byte counts would accept the wrong result.

## Proof and regression vectors

`sample` establishes the actual compressed bytes.
`stream` uses the shared encoder proof twice, since this
particular copy has dictionary-independent compressed spelling.
`lookup` and `supply` use the actual resource bank, including
the completed-resource test. `picked` proves the directory
choice, `file` the complete structure, and `changes` both
decoded results. `packets` extends them to arbitrary partitions
and both admission policies. The original threshold is 31.
The early cut violates it, and the trailing cut preserves it.
A later cut may still be dominated by a different safe placement.

[NAliasStudy](../NAliasStudy.lean) gives all sixteen wire images in [NAlias](Data/NAlias.csv). For testing it
also varies the pointer kind and requests sixteen output bytes.
Those variations are executable evidence. The formal two-archive
counterexample uses resource references and two output bytes.
Each case is checked at every two-part cut. Reproduce with `lake exe NAliasStudy | cmp - Research/Data/NAlias.csv`.

A future writer retaining compressed source headers must apply
the target check before ranking its alternatives. A writer that
rewrites absolute targets needs new layout and header proofs.
Accidental equality on a few sample inputs cannot authorize stale
references. The example concerns the independent Lean design.

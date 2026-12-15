# A complete length spelling in one 64-bit word

[Section 4 of RFC 9841](https://www.rfc-editor.org/rfc/rfc9841.html#section-4)
limits width to nine groups and constrains the continuation bits. The
grammar does not impose a shortest representation. Preserving only the
numeric length loses information. For example, zero has nine spellings.
The container directory may require the exact header on input.

## Derivation

In [VarintTerminal](../RCompress/Formats/Container/VarintTerminal.lean), `precise` proves both directions from the independent
`Spells` grammar. For length k between one and nine the possible values
are exactly 0 through 128^k − 1 and `expand k n` recovers their bytes.
The disjoint width intervals

    [128^k, 2 × 128^k)

therefore hold all the data in 64 bits. For a field of value n, save
128^k + n. Read the highest occupied bit h and subtract 2^h to return
the magnitude. Width is h divided by seven. Compute the expansion only
if the consumer needs byte equality. The terminal digit has its high
bit clear. Inserting it with that bit set in the
[pending register](ContainerVarintStep.md) produces the final word
directly. The proof of `final` includes the ninth group, where an
extra full-width shift would have been incorrect.

The exact number of distinct fields is 128 times the number of pending
prefixes, or **9,295,997,013,522,923,648**. The lower bound uses independent
prefix and terminal choices. Their output bytes are injective by length
and last octet, and `represent` supplies the converse. Any closed
encoder with a deterministic byte restorer must distinguish all of
them. The `bits` equivalence requires no choice of packing scheme.
A reader with access to the original bytes or a shortest-spelling
precondition has a different information requirement.

## Implementation and evidence

In a future implementation, use one bounded insertion and one leading
bit position per group in the scalar path. Decoding the length costs a
leading bit position, a shift and subtraction in this abstract model.
Recreating the spelling needs k output bytes with at most k−1 base-128
digit steps. The model does not count instruction selection, allocation
or cache effects. The inverse is specified on valid codes, so a trusted
internal terminal result and an external checkpoint require different
admission logic. Never reserve the all-ones value for failure.

[JFieldStudy](../JFieldStudy.lean) checks the independent grammar on all one- and two-byte fields,
then on boundaries and 8,192 deterministic samples per larger extent.
It checks a nonempty residual, terminal insertion and byte recovery.
The table [JField](Data/JField.csv) includes overlap in the samples. The sums detect drift
in the chosen coding and do not establish injectivity.

Reproduce with `lake exe JFieldStudy | cmp - Research/Data/JField.csv`.

# Accept every legal terminal half-byte

[NibblePrefix](../RCompress/Formats/Deflate/Coupled/NibblePrefix.lean) defines `Spells` by three independent productions.

- A first-half 15 stops immediately. Ignore the second half.
- A live index then 15 emits one last literal.
- Two live indices precede another spelling.

Use the [pair bijection](DeflateNibblePack.md) to derive the
unpacked bits. They consist of the canonical payload plus
fewer than eight unconstrained bits. The literal expansion
works for every history and window because it makes no copies.

[KNMemoStudy](../KNMemoStudy.lean) changes each possible high half on even outputs.
[KNMemo](Data/KNMemo.csv) records successful strict and suffix-preserving reads.
Canonicalizing and byte-comparing the *payload* would reject
other valid end padding. Compare only the template header. Reproduce with `lake exe KNMemoStudy | cmp - Research/Data/KNMemo.csv`.

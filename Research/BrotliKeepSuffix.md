# From suffix admission to byte-preserving execution

## Invariant and proof

[The address criterion](BrotliSourceBudget.md) compares
history offsets, offsets from the dictionary end and static
word indices. To use a different LZ dictionary require that
its K bytes are exactly the final K bytes of the original.
Keep every custom word list, transform and context order.
The window mode stays fixed for this pass. It therefore
also covers extended books whose identifiers exceed the
ordinary range.

[SuffixCopy](../RCompress/Formats/Brotli/SuffixCopy.lean)
proves equality of the complete executable copy result for
every remaining output credit and each matching address.

1. A local history reference still uses the same distance.
2. For a shared start j bytes from the end, K ≥ j.
   Dropping D−K bytes followed by K−j reaches D−j.
   The same first min(j,length) bytes are copied.
   Subsequent bytes use the same distance on the same
   augmented history. This includes crossing the entire
   source head and then overlapping the new bytes.
3. The static branch sees the same word index and the
   same contexts and dispatch order. The equality includes
   invalid lengths and failed lookups.

[SuffixTrace](../RCompress/Formats/Brotli/SuffixTrace.lean)
lifts this result to the relational copy rules and finite
instruction sequences, preserving every site, block category
and recent-distance update.
[SuffixReplay](../RCompress/Formats/Brotli/SuffixReplay.lean)
carries the result through all meta-blocks and preserves
the first alignment mark.
[SuffixCertificate](../RCompress/Formats/Brotli/SuffixCertificate.lean)
connects to the [indexed bit editor](FirstAlignment.md) and
proves the rewritten stream length as well as decoding.
The same-mode condition is essential to using just the
first alignment fix.

## File update

[DictionarySuffix](../RCompress/Formats/Shared/DictionarySuffix.lean)
reads the actual length field to find the first retained byte.
Produce at most eleven fresh bytes, consisting of the signature
and shortest integer for K. Forward the original file beginning
at offset `2 + original integer width + D − K`.
The result equals writing the trimmed file from scratch,
including any retained custom data. The new file is shorter by
at least D−K bytes. Redundant integer groups can save more.
The helper `File.cut` is a patch constructor for an already
validated file. It does not itself check the signature,
table validity or end of input.

[TrimmedPair](../RCompress/Formats/Shared/TrimmedPair.lean)
proves successful decompression of both dictionary and data
pairs given a validated source file, a certificate for its
data stream, admitted target and sufficient credit. There
is no container identity, external reference or resource
renaming guarantee. An independently stored dictionary must
remain available to other streams until their own references
have been checked. See [RFC 9841 §§3.2–7](https://www.rfc-editor.org/rfc/rfc9841#section-3.2).

## Experiments

- `lake exe BKeepStudy` compares [184 dictionary patches](Data/BKeep.csv)
  with fresh serialization, including custom tables, one extra
  high zero group and transitions at 128 and 16,384 bytes.
  It checks 216 periodic outputs at the suffix length and seven
  bytes longer. The latter exercise the RFC crossing model.
- `lake exe BKeepStudy --effects` covers [297,000 copy queries](Data/BKeepEffects.csv)
  with a fixed eight-byte dictionary, eleven history lengths,
  distances 1 through 20 and lengths 2, 4 and 31. There were
  59,073 address matches, including 12,675 cross-boundary
  dictionary copies and 4,337 successful static accesses.
  No matched address changed the complete execution result.
  Another 2,859 queries returned equal successful histories
  despite different addresses. The address filter is therefore
  sufficient for identical output but can exclude other
  content-specific coincidences.

The copy grid uses small abstract windows and resolved references.
It tests semantics. Individual tuples need not be encodable.
The [external crossing discrepancy](SharedDictionary.md) still
applies. A port can keep the original dictionary backing storage
and use an end-relative subspan. The Lean patch and the source
list conversions may allocate and traverse the suffix.

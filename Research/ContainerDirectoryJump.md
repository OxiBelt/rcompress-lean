# Direct access to the central directory

## Trust boundary

Use this path on a resident array already accepted by
the [framing and layout checks](ContainerLayout.md).
Keep the same footer convention and require the physically
last footer profile. This path reads the directory without
parsing the preceding resource data a second time. It
cannot establish whole-file validity from the suffix and
directory alone.

`Container.Access.index` returns three distinct outcomes.

- Failure to obtain a local answer.
- A successful no-directory result. This includes compact
  files and extended files with a zero pointer.
- The directory value, including the original header byte
  strings of the listed entries.

The argument `promised` chooses between the checked
[28-byte ending](ContainerFooterIndex.md) and the
[27-byte recovery](ContainerFooterMinimum.md). Both
algorithms assume the surrounding archive and pointers
have been validated. Setting this argument to false only
strengthens the **local** check.

## Proof

[LastFooter](../RCompress/Formats/Container/LastFooter.lean)
joins the unique offset of the footer to the final chunk
and proves that its physical span reaches the file end.
[JumpChunk](../RCompress/Formats/Container/JumpChunk.lean)
peeks at most nine length bytes at the supplied offset.
It checks the extent and runs the original grammar on the
isolated chunk. `read_iff` requires the indicated start
and an exact consumed word even if bytes follow. This
admits directories before their listed resources.

[JumpDirectory](../RCompress/Formats/Container/JumpDirectory.lean)
uses the directory pointer relation to recover the complete
index. [IndexLayout](../RCompress/Formats/Container/IndexLayout.lean)
proves the result for every accepted physical-last layout.
[DirectoryRequest](../RCompress/Cost/DirectoryRequest.lean)
bounds requested bytes by the actual directory chunk size
plus 38 for checked ending or 37 with the promise. The
bill includes one flags byte, a footer suffix and a
separate length peek, including any repeated requests.
With no directory at an extended footer the caps drop
to 29 and 28. A compact file takes just the flag.

## Evidence

Run `lake exe CDirectoryStudy`. [All 46 layouts](Data/CDirectory.csv)
agreed under both retrieval modes, covering two footer
conventions. A directory at offset five points to
a following resource. Both use redundant length fields.
Changing one copied-header octet preserves the local
directory parse while invalidating layout. The test
checks this failure of local validation explicitly.

For a one-MiB stored resource the array has 1,048,606
bytes. The directory occupies 11 bytes. Checked retrieval
requests 49 bytes, with the first nine directory octets
counted again. For 1,024 four-byte resources the
15,359-byte file has a 7,156-byte directory. Here
the checked bill is 7,194 bytes. The owner array and
the directory allocation are separate costs. Small files
may have a bill above the entire file size.

The model charges requested octets after array construction.
The grammar can allocate internal lists and the exercise
does not price seeks, pages or cache misses. An indexed
port should check addition at each offset, impose a storage
limit before materializing a large directory and reuse
bytes from the length peek when convenient. The checked
ending still cannot justify following an unvalidated
directory as authoritative.

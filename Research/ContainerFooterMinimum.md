# Exact suffix lengths for recovering a footer

The observation is the total byte length and a contiguous
suffix of at most k bytes. Return the footer values **and**
its physical width, or failure if there is no such suffix.
This is a terminal-chunk query. It makes no claim that the
prefix is an archive. For the promised case require a
successfully decoded file with a physical final footer.

## One byte less with a promise

The [general reader](ContainerFooterIndex.md) needs 28
bytes. With a promise of a footer, take 27 bytes starting
at the end and append 147 decimal to the reversed sample.
Run the same backward recognizer.

[FooterPromise](../RCompress/Algorithms/FooterPromise.lean)
proves the shortcut. Any footer of at most 27 bytes is
complete before the synthetic byte. A 28-byte footer
forces both reversed integers and the forward length
field to occupy nine bytes each. The payload size
including the type tag must be 19. Thus the leading
byte of the length field must be 128 + 19 = 147, exactly
the missing byte.

## Why both lengths are minimal

[FooterPairs](../RCompress/Experiments/FooterPairs.lean)
gives complete 37-byte file witnesses. Each valid file has
a single visible empty resource. File size is unspecified
and no directory is present. The reversed zero values
are each encoded in nine bytes.

1. The first file uses nine length bytes. The second
   inserts one padding byte before the footer and uses
   eight length bytes. Their last 26 bytes are identical.
   Both extract the same resource under the default
   profile with no output credit. The correct physical
   footer widths differ.
2. Change the first length byte of the first file to
   148. The last 27 bytes stay unchanged, but the footer
   ceases to exist. Substituting 147 now gives a false
   acceptance.

[FooterMinimum](../RCompress/Cost/FooterMinimum.lean)
uses these collisions to rule out every shorter suffix
for arbitrary deterministic answer functions. Do not
apply the conclusion to random access outside the suffix
or to an API that needs only the directory pointer.

## Experiment

`lake exe CPromiseStudy` uses all 729 width triples and
both size zero and declared size 37. Insert padding
before the footer as needed. Check all 1,458 files by
full resource extraction, then group by successively
longer suffix samples. An extra answer is a distinct
answer beyond the first in the same sample group.
[The table](Data/CPromise.csv) shows two extra answers
at length 26 among valid files and none at 27. Adding
the invalid file leaves one extra answer at 27 and
none at 28. This is a tight window bound for the
specific question, not a guarantee about the contents
of the preceding chunks.

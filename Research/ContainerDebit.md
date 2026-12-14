# Stopping a directory scan at the first failed debit

The input is exactly the sequence of directory entries
after the repeat-series pointer. Use an indexed region
of the original file. The result is the remaining output
credit or failure. Charges include hidden resources,
metadata and continuations. They are measured in bytes
of decoded content.

## Procedure

Choose a retained sample width clamped to 18 through 617.
If no bytes remain, return the unused credit. Otherwise
recover one [bounded entry](ContainerEntryProbes.md).
On failure or a charge exceeding the available credit,
stop immediately. On success advance by the observed entry
width and deduct its charge. Reading a zero-charge item
still consumes at least five input bytes. Keep just the
current row and the remaining region in a loop.

[DirectoryItems](../RCompress/Formats/Container/DirectoryItems.lean)
specifies the sequence independently and proves equivalence
with a list of entries followed by [row reconstruction](ContainerListing.md).
[EntryDebit](../RCompress/Algorithms/EntryDebit.lean) proves
termination, both directions of successful execution and
the exact remaining credit. [EntryStop](../RCompress/Cost/EntryStop.lean)
proves the number of attempts on B bytes is at most
⌊(B+4)/5⌋, including the first failure. On any well-formed
sequence, row i is consulted exactly when i is in range
and the total charge *strictly before* it is at most
the available credit. A test for strict inequality would
incorrectly skip zero-charge rows or the first unpaid item.

The source array, index location and decoder state are
separate. Each independent request touches at most 617 bytes.
A fixed-buffer implementation can keep workspace independent
of the number of rows. The theorems count attempts and input
extents. They do not certify native memory allocation.

## Evidence

`lake exe CDebitStudy --oracle` tries short prefixes,
single-bit changes, maximal header copies, varied limits
and widths below and above the clamp. All [16,912 calls](Data/CDebit.txt)
matched full list interpretation and subtraction. The
same probe count can cover multiple widths. A count below
the general ceiling can also occur on successful long entries.

`lake exe CDebitStudy` produces the [position sweep](Data/CDebit.csv).
One entry costs seventeen bytes and every other entry costs
zero. At credit sixteen on 4,096 entries, placing the charged
entry first, in the middle or last requires 1, 2,049 or
4,096 attempts respectively. Credit seventeen visits
all entries. Both endpoint sample widths agree. The
fixtures isolate the entry algorithm and need not be
directory copies of a real file.

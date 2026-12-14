# Reading a directory entry with bounded probes

A central directory has an outer byte limit. Stay within
that region even if the underlying file continues.
[IndexRegion](../RCompress/Formats/Container/IndexRegion.lean)
maintains an interval in a resident array. A sample clips
at the interval end. [IndexProbe](../RCompress/Formats/Container/IndexProbe.lean)
characterizes successful partial grammar reads, including
the original bytes consumed, with a nine-byte specialization
for varints. Neither cursor advancement nor taking an
initial subregion allocates the entire file as a byte list.

## Three alternatives

1. Sample up to [617 bytes](ContainerEntryLimits.md) and
   read one complete entry. Interpret the copied header.
2. Sample up to 18 bytes for the two initial integers,
   the offset and the copy length. Check that the copy
   has at most 599 bytes and fits. Fetch it separately,
   including any bytes already sampled.
3. Choose any initial width w ≥ 18. Interpret the two
   leading varints from the sample, retain the part of
   the copy already in hand and request just its missing
   suffix if necessary.

[EntryPeek](../RCompress/Algorithms/EntryPeek.lean)
proves both the maximum-width and staged readers equivalent
to the independent entry grammar followed by row recovery.
[EntryRetain](../RCompress/Algorithms/EntryRetain.lean)
proves equality everywhere with the retained version. A bad
copy, truncation or oversized claim cannot cause the staged
reader to copy a huge byte range before failing.

## Cost model

[EntryPeeks](../RCompress/Cost/EntryPeeks.lean) charges
bytes requested on a successful n-byte entry with s bytes
remaining, including repeated requests. Retaining the
prefix costs max(n,min(w,s)) bytes and needs a second
request exactly when w < n. At w = 18 this avoids between
zero and sixteen duplicate bytes relative to staging.
It also minimizes requested bytes among the candidate
widths. The largest width always suffices in one request.
This comparison assumes no reuse of overshoot at the next
entry. It omits cursor arithmetic, parsing, request setup
and allocation costs.

## Evidence

Run `lake exe CProbeStudy --oracle`. [11,286 probes](Data/CProbe.txt)
over widths and truncations and 1,024 extra byte-pattern
controls agreed. `lake exe CProbeStudy` compares
[seventeen widths per workload](Data/CProbe.csv), retaining
the frontier for calls and requested bytes separately in
each layout. These are concatenated individual entry
fixtures, not claims about semantically decodable archives.

- On 256 minimum entries the 617-byte rule costs 120,191
  requested bytes. At width 18 this drops to 4,584 with
  the same 256 calls. Separate staging requests 5,352.
  All three read more than the actual 1,280 bytes.
- On 64 maximum entries the two retained widths both
  request exactly 39,488 bytes. The larger one halves the
  request count.
- In the grouped mixed case, width 18 needs 448 requests
  and 44,224 bytes. Width 20 needs 384 and 44,608.
  The maximum width needs 320 and 197,440.

Reuse across entries, speculative prefetch or a known
workload distribution would give different scheduling
problems. A future reader can avoid a copy for rows
already entirely within its current buffer.

# Requesting the longest safe header fragment

A streaming consumer may want fewer calls while
placing a strict bound on how much body data can
arrive with the last header request. [HeaderPolling](../RCompress/Formats/Gzip/HeaderPolling.lean) fixes
a positive request cap C and an allowance A.
For each live prefix x let d(x) be the minimum
number of bytes needed for a complete header.

## From certainty to a request

Request min(C,d(x)+A) bytes. Every compatible
completion needs at least d(x) bytes, and a
specific one achieves that number. Thus this is
the largest request safe uniformly over possible
future bytes. In a string field the next byte
might already be the terminator. In an opaque
countdown the reader can often request more.

The optimality theorem compares schedules respecting
that same information restriction. Advancing farther
cannot move the earliest possible absolute completion
earlier on the fixed successful input. The maximal
policy therefore reaches at least as far for each
request count. The proof also bounds total requested
bytes by the header length plus A. The executable
driver returns the exact unread suffix. If C ≤ A+1
the policy always requests the cap while waiting.

This model counts requests, not transport operations.
Actual short reads, readiness and time between
packets can change service latency. A future reader
should preserve unread bytes and decide whether
a requested size is available before waiting for
more input.

## Replay

[CWhenStudy](../CWhenStudy.lean) checks eight headers and 148 combinations
of cap and allowance. For four small headers with
caps at most four it compares against 36,880 legal
schedules. Within each input and cap, it retains
the first tested allowance attaining each strict
reduction in requests. This gives 71 efficient rows
under the request-count and allowance model.
Actual read-ahead is a separate observed column.

For the all-options 196,625-byte header at cap
64, zero allowance takes 39,256 requests. Allowing
seven bytes gives 13,537 requests and actually
reads six extra bytes. Allowing 63 gives 3,073
requests and reads 47 extra bytes. These are
different workload choices. Replay [CWhen](Data/CWhen.csv) with
`lake exe CWhenStudy | cmp - Research/Data/CWhen.csv`.

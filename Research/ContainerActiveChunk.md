# Which bytes belong to an active chunk?

The [boundary theorem](ContainerFramePauses.md) describes
only a fully consumed sequence of words. The complementary
state is an active chunk with the same delivery cursor the
consumer had when that chunk began.

[ActiveChunk](../RCompress/Formats/Container/ActiveChunk.lean)
proves `between_iff`. A paused interior state with cursor i
exists exactly when there is a completed boundary transcript
through byte count i followed by a **nonempty** suffix on
which the independent chunk scanner requests another byte
in the stated phase. The proof analyzes the last offered
byte to locate the boundary and inducts over the pending
word to reconstruct the forward execution. No byte can
belong to two completed words.

The cursor makes this decomposition unique as a split of
the input. For received size N, taking i bytes recovers
the delivered prefix and dropping them recovers the entire
unfinished word. Its length lies in

    0 < N−i < 9 + min(body cap,2^63−1).

The stored word buffer has at most N−i bytes. In a length
phase those digits are represented by the sentinel
register. The body phase includes the original length
spelling and the saved reversed bytes. These are bounds
on retained word data, independent of the weight of
the consumer state. Closing while inside always fails.
Separately, before any words are entered, the received
bytes plus the remaining signature equal the required
signature exactly.

[LActiveStudy](../LActiveStudy.lean) checks 6,700 prefixes
including body caps 0, 4, 16 and full range. At all 1,888
inside pauses the test reconstructs both the completed
frame and the paused gate from the split and verifies
that EOF fails. Forty pauses wait for length digits.
One vector contains eight high zero groups before the
terminal. The largest observed retained body-phase
total was 112 bytes. Replay [the table](Data/LActive.csv)
with `lake exe LActiveStudy | cmp - Research/Data/LActive.csv`.

Persist the absolute cursor of the most recent successful
delivery separately from the amount offered by the transport.
A late chunk rejection must not debit or publish it twice.
A port with a zero-copy view must also price any backing
buffer pinned by the suffix.

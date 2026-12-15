# A packet reader for Shared Brotli lengths

[RFC 9841 §4](https://www.rfc-editor.org/rfc/rfc9841.html#section-4)
gives seven payload bits per byte, least significant
group first, with at most nine bytes. A set top bit
means more input is required. A ninth such byte is
invalid. The grammar does not impose shortest form.
A captured spelling can matter later when checking
the exact length field copied into a directory.

## Live and terminal states

[VarintFeed](../RCompress/Formats/Container/VarintFeed.lean) stores the continuation bytes seen so far.
A low byte terminates, reconstructs the number and
returns the entire spelling. A high byte appends
to the pending list only if room remains for a
terminator. The final input cursor leaves following
bytes untouched. The proof relates this scanner to
the independent byte grammar and proves the reverse
direction for every accepted field.

`reachable` identifies a waiting prefix exactly.
It contains between zero and eight high bytes and
no unread input. `steps` bounds additional calls
by nine minus the previous prefix length. The
reader from its initial state uses at most the
smaller of the available input length and nine
calls. This excludes list traversal during assembly.
Saving eight whole bytes plus a length is a simple
starting point for a more compact checkpoint.

A future reader must distinguish an incomplete high
prefix on a packet cut from failure at finalization.
It must not wait for a tenth byte to diagnose the
overflow. Returning the original spelling also
avoids silently changing external offsets.

## Evidence

[VLexStudy](../VLexStudy.lean) covers terminal digits, redundant spellings,
maximum values, cuts without a terminator and an
overflow family. Of 1,316 inputs, 1,170 terminate,
18 remain pending and 128 reject. All 66,630 ordered
three-packet partitions produce the same gate and
unread tail, including empty packets. Replay
[VLex](Data/VLex.csv) with `lake exe VLexStudy | cmp - Research/Data/VLex.csv`.

# Exact acceptance regions for packetized extraction

Encoded chunk size and newly decoded bytes constrain different
parts of the stream. A valid archive can require many more
decoded bytes than it exposes. A large padding chunk can
require substantial encoded storage without adding any decoded
content.

[PacketCredit](../RCompress/Formats/Container/PacketCredit.lean)
pairs the budget-independent [archive relation](../RCompress/Formats/Container/Credit.lean)
with the maximum encoded payload size over all chunks. The
relation is independent of the packet boundaries, caller budget
and body cap. The original frame inspector determines one
structure, so it determines a unique peak. The exact-credit
argument supplies uniqueness of the archive and total amount.

Let C be the total, M the largest body and A the archive.
For any packetization of the same complete input, at decoded
budget K and body cap B,

    decode = some (A,K−C)   if C ≤ K and M ≤ B
             none           otherwise.

The success characterization also goes the other way. A
successful packet run has such a budget-independent witness.
The proof lifts exact repricing through the interrupted
Brotli channel. Its continuation needs the backward future
condition in the original proof. A simple count of delivered
bytes alone would be insufficient for that step.

The module proves resegmentation and exact propagation of
additional credit. It transfers round trips across arbitrary
cuts for the compact and indexed raw writers and an ordinary
compressed stream with the specified stream and size premises.

## Boundary tests and use

[LCreditStudy](../LCreditStudy.lean) tests nine accepted
inputs at zero, neighboring and excess values of both
limits. For each of 17,040 combinations including packet
cuts, compare the entire optional archive and refund.
6,777 passed the two limits. Examples include

| Case | Total C | Largest body M | Visible bytes |
| --- | ---: | ---: | ---: |
| Hidden | 2 | 8 | 0 |
| Annotated | 56 | 92 | 5 |
| Shared dictionary | 132 | 20 | 128 |
| Interrupted stream | 5 | 14 | 5 |
| Large padding | 1 | 256 | 1 |

Replay [the table](Data/LCredit.csv) with
`lake exe LCreditStudy | cmp - Research/Data/LCredit.csv`.

A port should debit decoded content exactly once per completed
content transition, including hidden resources and metadata.
Keep a separate body-size check before buffering. These
bounds do not by themselves limit total file length, the
number of empty resources or stored directory information.
The theorem assumes a valid complete archive when stating
sufficiency of the two budgets. It does not predict that
a malformed input could be fixed by increasing them.

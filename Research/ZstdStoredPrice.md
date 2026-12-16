# From scaled charges to actual section bytes

## One floor after all payments

For no sequences the sequence section is one byte and the
variable bits total zero. Otherwise, write the count and one
mode byte. The reverse bitstream needs floor((17+V)/8)+1
bytes for V variable bits, the initial state fields and the
stop bit with its padding. Combining the whole-byte terms
in [the scaled charge](ZstdStoredTariff.md) and flooring once
therefore gives precisely the sum of the section sizes.

[StoredPrice](../RCompress/Formats/Zstd/Joint/StoredPrice.lean) proves this arithmetic with the separate quotient tally.
It establishes successful sequence serialization using a
valid expansion and the group execution proof. The [literal
identity](ZstdStoredLiterals.md) and existing wire-size proofs
then give actual length. The scaled amount lies between
eight times this length and that value plus seven.

## Controls and applicability

[ZPaymentStudy](../ZPaymentStudy.lean) uses real raw and run-length literal sections and
explicit-offset sequence lists. The 121 controls include
zero sequences, one match, both sides of count 128 and all
eight residues. Thirteen cases have residue seven. Adding
seven before division on this particular tariff would
overprice the nonzero residues by one byte.
Reproduce [ZPayment](Data/ZPayment.csv) with `lake exe ZPaymentStudy | cmp - Research/Data/ZPayment.csv`.

This proof prices a candidate payload even when it is too
large to put on the wire. The block header, an admission
test on both lengths, frame overhead and the raw block
escape must be handled when selecting an actual frame.

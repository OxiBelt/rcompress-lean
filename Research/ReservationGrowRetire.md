# Retire Brotli history at terminal syntax

[RetireBank](../RCompress/Algorithms/Reservation/RetireBank.lean) allows a completed bank in either its live form or a count-only form. A terminal state cannot demand a new context, transformed word or distance. Once output is transferred to the consumer, rebuilding its ring would only retain dead data. Set both ring and pending reservations to empty.

No read step does not imply a valid file. A partial terminal byte can contain nonzero fill, and a later packet can supply extra whole bytes. Keep the bit suffix and the syntax tag. [OAEndStudy](../Experiments/OAEndStudy.lean) checks several suffix lengths and contents against both representations in [OAEnd](Data/OAEnd.csv). The count-only form applies after transferring pending bytes, never before the consumer sees them. Reproduce with `lake exe GrowingBankStudy OAEnd | cmp - Research/Data/OAEnd.csv`.

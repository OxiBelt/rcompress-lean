# From trained payloads to complete DEFLATE blocks

Fix the tokenization. A dynamic header can overturn a
[payload minimum](DeflateAliasTraining.md). Keep both
trained **book pairs**, including the strict one.
Optimize all complete-profile header encodings for each
pair. Also minimize the spelling cost under each book,
allowing the strict-trained book to use alternate events
in this opt-in comparison. Retraining is a proposal
generator here. The two books need not attain the best
whole-block price over all possible data books.

## Exact comparison and release policy

[AliasCodes](../RCompress/Formats/Deflate/AliasCodes.lean)
uses the [joint header oracle](JointHeader.md). Charge
three control bits in each case. Select the shorter bit
sequence, preferring the ordinary-trained book in a tie.
[AliasPadded](../RCompress/Algorithms/AliasPadded.lean)
minimizes the final bytes over all compatible spellings
and all legal complete headers for the two books.
When a strict encoding with the ordinary-trained book
ties in **bytes**, emit that exact strict stream even
if an alternate saves a few bits. This policy applies to
one final block starting at bit zero. An internal boundary
can have a different alignment objective.

[AliasConflict](../RCompress/Formats/Deflate/AliasConflict.lean)
shows why a strict option must remain separate. A strict
read of a compatible proposal would have to use its
header, parse and ordinary event bits. The alternate
training has no 285, so this is possible for it only
when there are no such copies and the training problems
are identical. In either case successful strict syntax
forces the same block as the strict reference. Thus
switching for a byte saving always causes strict rejection,
independently of the history, credit or suffix.
[AliasPremium](../RCompress/Cost/AliasPremium.lean)
proves the exact outcome of either policy and supplies
pre-emission prices for both candidates.

## Approximation against every competing data book

The payload-optimal book has a certified header H. Its
body is no more expensive than that of any rival using
the same parse. Optimizing over both books cannot cost
more than this candidate. Against a competing complete
header of h bits, the selected pre-rounding **minimum**
therefore exceeds the rival by at most H−h bits, as a
signed difference. The actual byte policy retains the
same padded length.

[AliasFull](../RCompress/Cost/AliasFull.lean)
constructs a direct four-bit description of each data
width with 71 fixed bits of metadata. The trained book
has at most 286 and 30 entries, so H ≤ 1,335.
The [complete header floor](DynamicMinimum.md) gives
h ≥ 83. Thus the possible penalty is at most 1,252 bits
or 157 bytes. This conservative bound has no sharpness
claim. The scope excludes other parses and block types.

## Data

The [60 synthetic cases](Data/DWire.csv) reproduce the
earlier training grid. The two decision columns name
the winning **training case** before byte release, with
true for the book trained on 284. Counting the header
reversed 14 choices. Nine went from normal training
to merged and five went the other way. Two ordinary
books also benefited from changing the spelling without
changing the training. Of 22 strict bit savings, ten
survived rounding. They saved eleven bytes in all.

For `tail-1`, the payload grows from 244 to 247 bits
but the header shrinks from 131 to 124. The final block
moves from 48 to 47 bytes. For `tail-64`, saving five
payload bits would cost seven header bits. The strict
result stays at 113 bytes.

Run `lake exe DWireStudy` for the full comparison and
`lake exe DWireStudy --quick` for the six routine cases.
Checks include both readers with a two-byte suffix and
one history byte. The reference recomputes some exact
headers to exercise independent entry points. A port
should retain each result and charge actual header work
separately from payload training and byte emission.

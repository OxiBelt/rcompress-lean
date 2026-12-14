# Two complete Shared Brotli streams require 68 bits of retained state

## Interface and scope

Fix one available, validated dictionary and standard context bundle.
Process the first complete input including its output limit. Retain
an n-bit word and release the input. Later, upon receiving a second
complete input, report the maximum common cut whenever the two
streams are valid with this dictionary. The second computation can
read the dictionary and the new input and do unlimited work. No
information about the first input can survive outside the word.
The stream windows keep their original modes. The optimization
is over address-preserving suffix changes.

[PhysicalMinimum](../RCompress/Cost/PhysicalMinimum.lean)
proves n ≥ 68. [PhysicalPrice](../RCompress/Algorithms/PhysicalPrice.lean)
matches this with 68 bits. This strengthens the
[abstract reduction](SharedGroupWidth.md) by restricting the
adversary to inputs accepted by the actual file parser.

## Construction

Choose D = 2^62−16 and use that many zero LZ bytes together
with the fixed two-word custom static dictionary of
[the sharpness family](BrotliTradeSharp.md). For each pair
(i,M) from the 46 × (2^62−2^57) family, the first file has
extended syntax at exponent i, S(i)+M literal bytes and
then a single static word at distance S(i)+D+1. Here
S(i) = 2^i−16. [GroupPhysical](../RCompress/Cost/GroupPhysical.lean)
checks that the full numerical range 1 through 2^63−4
can be represented at zero postfix and zero direct codes
and realizes the required site using a legal coding header.

Use cuts c through 2^62−2^56. Any larger cut is above every
first-file maximum. The second file needs only four output
bytes. Give it one copy reference at distance D−c before
any local history, with no literals. At least four dictionary
bytes remain available, so no crossing is needed.
[ProbeWire](../RCompress/Experiments/ProbeWire.lean) and
[ProbeClient](../RCompress/Experiments/ProbeClient.lean)
prove that this realizes exactly the requested probe.
The maximum after adding it equals c precisely when the
original stream allowed c.

If two first files received one word, the same second
input would give the same result for both. The probe
construction therefore forces equality of every tested
cut decision, hence equality of the two parameters by the
distinguishability theorem. The family is larger than 2^67.

For the upper bound, independently plan each input with the
same dictionary and encode each client summary. Combine
the words and report the normalized cap. The proof
`pair` works for any successfully planned pair under
the full dictionary limit, including repeated inputs.
A port that must transmit a rejection status in the
same field would have an additional requirement. This
interface assumes successful input validation and excludes
all temporary storage and the shared dictionary.

## Execution and limits

The largest instances are finite semantic witnesses. Neither
their exabyte-scale buffers nor their encoded files were
allocated. The theorem uses the full extended profile of
[RFC 9841 §§5–7](https://www.rfc-editor.org/rfc/rfc9841#section-5).
A deployment with independent size limits has a smaller
domain and may support more compact representations.

`lake exe BPhysicalStudy` regenerates
[48 sets of smaller instances](Data/BPhysical.csv). At
dictionary sizes 2,048 and 4,096, vary the initial exponent
and the distance from the original window boundary. Use
probe cuts around the first positive gap and the slack
limit, checking the decoded custom word, four probe bytes,
packed join, full planner and enumeration of 53 windows.
There were 284 pair queries, with 94 exact hits at the
requested cut. Taking the smaller of the two separate
maxima would have failed on 98 pairs. The same code is
used for all these queries. Their distribution has no
claim of representativeness.

# Separating the remaining record charges

The [alternative construction](GzipValidationSwitch.md)
forces requests inside a long payload. To convert
this into an excess over ordinary validation, one
must still pay for the remaining records. [ValidationExterior](../RCompress/Formats/Gzip/ValidationExterior.lean)
splits the actual request list by position. Every
request, including a duplicate, belongs to exactly
one part.

## Outside accounting

Suppose the input contains a payload of length
d ≥ 65,280. Write i for its descriptor address.
The interior is the open interval (i+4,i+4+d).
Assume every high byte of the earlier records
and of this record is observed. The proof charges
distinct outside positions for three observations
per record, including those after the jump.

The second identifier and high length byte of
an earlier record are outside. If its low byte
is missing, the [validation accounting rule](GzipSubfieldValidation.md)
charges a substitute at the next record start or
four bytes farther. This still lies at or before
i+4. For the large record itself, a substitute
lies at or after i+4+d. The short remaining region
after the large record already requires three
probes per record, all on the far side.

The exclusion of the first payload byte matters.
Calling the whole payload internal would risk
double counting an earlier substitute. The proof
also retains the distinction between a count of
distinct essential positions and an execution
trace that can contain repeated requests.

## Evidence and interpretation

[GExteriorStudy](../GExteriorStudy.lean) places a large record anywhere among
empty fields and varies its low length byte.
The ordinary reader pays exactly three probes per
record and none internally. Appending 765 internal
charges, whether all different or all repeats,
saturates the additive accounting identity. These
augmented traces test the partition. They are not
presented as useful validation policies.

Replay [GExterior](Data/GExterior.csv) with `lake exe GExteriorStudy | cmp - Research/Data/GExterior.csv`.

# Deriving a scanner from legal header suffixes

The [50-bit scanner](GzipHeaderResumption.md)
establishes the minimum fixed width for live states
but may reserve many unreachable or equivalent codes.
To find the population independently, start with the
remaining language at each byte boundary.

[CTagsModel](../RCompress/Formats/Gzip/CTagsModel.lean) describes a body by an opaque byte count,
a phase and an optional running CRC. The phase
specifies a list of terminated strings or an
unfinished two-byte extra length, possibly including
the known low byte. In a raw continuation, remove
exactly the opaque bytes, discharge the length and
string obligations, then account for the optional
checksum on the preceding data. No terminator can
be consumed by the checksum step.

## Refinement

For an incomplete prefix the next-byte transition
recognizes exactly the tails that would complete it
after that byte. It updates the optional CRC only
on bytes belonging to the header core. The fixed
opening and the final checksum bytes have separate
states. [HeaderStates](../RCompress/Formats/Gzip/HeaderStates.lean) relates the resulting state machine
to a valid serialized header followed by arbitrary
unread bytes. The projection forgets the values
of optional metadata. It keeps the end of the
header observable. `cuts` proves resumption at
every split.

For an implementation, a skipped byte, a length
byte and a string byte have different effects.
Avoid interpreting a zero in the skip region as
a string terminator. Once the last optional field
has ended, compare the checksum bytes without
advancing the register over them. Per-byte control
uses one transition. The direct scanner still has
unminimized counters and labels.

## Evidence

[CTagsStudy](../CTagsStudy.lean) checks zero, one and two string obligations
with both choices of XLEN and FHCRC. At each setting
of the two bits the flag groups contain two, four
and two patterns respectively. Five lengths give
160 cases with 80 checksum perturbations.

[CReadStudy](../CReadStudy.lean) checks 944 valid cuts, 752 truncated cuts,
976 checksum-error cuts and 6,608 reserved-flag
cuts. It compares both the parse and the consumed
byte count with the ordinary parser. Replay
[CTags](Data/CTags.csv) with `lake exe CTagsStudy | cmp - Research/Data/CTags.csv` and [CRead](Data/CRead.csv) with `lake exe CReadStudy | cmp - Research/Data/CRead.csv`.

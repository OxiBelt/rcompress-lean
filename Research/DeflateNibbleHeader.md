# Certify all 242 aligned headers

[NibbleHeader](../RCompress/Formats/Deflate/Coupled/NibbleHeader.lean) checks one finite universally quantified statement in
the kernel over all 242 origins. The target is generated from
the consecutive alphabet and a separate zero distance vector.
It does not use the output of the encoder as the specification.
The command interpreter theorem lifts the equality to the
declarative width grammar.

Header construction is bounded independently of source length.
The lead occupies 88, 96 or 104 bits with the framing already
included. A decoder may start at the next whole byte only after
the actual lead has been established.

[KNCodeStudy](../KNCodeStudy.lean) decodes real metadata and commands. [KNCode](Data/KNCode.csv) includes
the retained suffix length and a check after removing exactly
one bit. That experiment concerns the given script endings. Reproduce with `lake exe KNCodeStudy | cmp - Research/Data/KNCode.csv`.

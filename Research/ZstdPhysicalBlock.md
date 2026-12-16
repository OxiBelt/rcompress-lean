# Admit real Zstandard block offers

## An answer contract for frame writers

The provider supplies an executable solution list and a proof of
coverage for the original complete-path tariff. This accepts a
solver that uses a different provisional terminal price during
search, provided the final contract is restored. The initial
box solver is an instance of this interface.

## Make the block boundary explicit

[PhysicalBlock](../RCompress/Formats/Zstd/Joint/PhysicalBlock.lean) starts from an arbitrary closed token expansion. Older
history can be adjoined without changing its relative reads.
Group literals into the stored pool and gather sequences
with explicit offsets. The literal writer preserves the
saved tree, and a nonempty predefined sequence section
updates the tables and repeat history. The proof supplies
an interpretation for every earlier history, initial tracks,
last-block flag and both window rules.

A semantically correct payload can still exceed the block
limit. The exact guard in this 128 KiB profile is that its
transmitted size is at most 131,072. A three-byte block
header precedes it. Choosing the smaller payload against
the raw or run-length alternative always meets this guard.
A tie takes the plain block and keeps the earlier tracks.
See [RFC 8878 §3.1.1.2](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.2).

## Boundaries and replay

[ZBlockStudy](../ZBlockStudy.lean) checks block parsing with a sentinel suffix and
tests repeat-state transfer. Mixed all-literal input of
131,068 bytes produces exactly 131,072 compressed payload
bytes. One more source byte overflows. The two raw escape
blocks take 131,071 and 131,072 bytes including their
headers. The grid also exercises a run-length escape and
selected compressed offers. Reproduce [ZBlock](Data/ZBlock.csv) with `lake exe ZBlockStudy | cmp - Research/Data/ZBlock.csv`.

A future encoder can compare the [stored price](ZstdStoredPrice.md)
before generating the rejected candidate. Neither the
three-byte header nor any frame fields enter the entropy
tariff itself.

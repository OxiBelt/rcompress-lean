# Ranking histories across partial byte packets

The [fused writer](ContainerTileFusion.md) assumes
a complete canonical prefix. [TilePackets](../RCompress/Formats/Container/TilePackets.lean) replaces that
assumption with a byte transition and an explicit
end-of-prefix operation. The surrounding container
reader must still supply the chosen prefix boundary.
This specialized machine cannot decide that an
arbitrary next archive byte starts a different section.

## Live state

Check the fixed nine-byte introduction incrementally.
Thereafter the scanner keeps the lagged rank register
and one of four phases. At a tile boundary byte zero
commits a blank. Byte three starts a four-byte resource.
Its remaining bytes must be 02 00 followed by zero or
one. The rank changes only when the tile is complete.
If fewer than four bytes remain in the extent budget,
reject the start immediately. An incomplete phase
is pending on a packet cut and fails at finalization.

`Valid` relates a waiting state to the supplied prefix
and a successful ranking of the complete tiles. Each
accepted step preserves it. The independent completeness
direction folds the actual encoding of a successful
ranked word. Thus `correct` equates a list of packets
with [mixed encoding](ContainerTileMixed.md) of their
concatenation. The inverse theorem composes that result
with the cached decoder under arbitrary directional
budgets.

## Limits and evidence

An accepted live prefix has at most 112 bytes. The
reader processes one byte per transition with at most
one tile update on a transition. The header state
stores a remaining part of a constant. No payload
buffer is needed for this particular grammar. The
65-bit output at finalization does not account for
the cost of saving a partially matched prefix.

[TPacketStudy](../TPacketStudy.lean) tests 928 histories through extent 104,
including both conventions and one-byte packet
sequences. It splits each prefix at every position,
inserting an empty packet. All 61,614 split results
match. The run visits 26,424 incomplete resource
states and checks 588 immediate length refusals.

Replay [TPacket](Data/TPacket.csv) with `lake exe TPacketStudy | cmp - Research/Data/TPacket.csv`.

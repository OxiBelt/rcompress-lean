# Writing a directory at a selected physical gap

Fix an ordered list of writable chunks and a
split into an earlier and a later side. Require
the input to contain no directory or final footer.
[PlacedFrame](../RCompress/Formats/Container/PlacedFrame.lean) constructs the physical template, solves
it with the [ordered event algorithm](ContainerThresholdMerge.md)
and checks that the pointer fits and the resulting
resource order is allowed.

## Assembly

Insert the chosen directory and append a final
footer. The footer carries the absolute directory
address and a zero file-size field, the permitted
unspecified value. Use the selected convention
to encode the extended flag. The proof tracks
locations on the two sides of the insertion,
the first repeated metadata position and all
copied headers. Only the inserted directory
contributes a directory entry to the structural
check. The new footer is physically last.

Under the plain-source hypothesis `roundtrip`
proves the inspector returns the exact constructed
frame. Its directory has minimum physical size for
that template. `exists_iff` characterizes when the
writer can return a file. A successful frame layout
does not by itself prove each resource payload
decodes under a particular dictionary policy.

## Evidence and placement choice

[DFrontStudy](../DFrontStudy.lean) checks full extraction for the generated
resources, exact frame size and single-byte packet
framing under four profiles. At a boundary with
directory position 118, spans nine and ten both
give valid files returning the same empty resource.
The writer chooses the smaller. It also rejects
an inadmissible insertion.

At 64 resources under the ordinary footer bit and
strict trailing policy, gap zero gives 1,028 bytes
with 256 queued header bytes. Gap 32 gives 1,013
and 128. Gap 64 gives the same 1,013 but 256
queued bytes. The comparison is for the entry
queue only. Search other gaps when size, peak
memory and startup have different importance.
The fixed-gap algorithm still recomputes prices
when invoked independently for all placements.

Replay all 636 cases in [DFront](Data/DFront.csv) with `lake exe DFrontStudy | cmp - Research/Data/DFront.csv`.

# Reserve a genuinely implicit zero slot

[FixedDefault](../RCompress/Formats/Zstd/Catalogue/Allocation/FixedDefault.lean) tracks two separate facts. A numeric zero in the request stream may refer to an explicit default, which participates in the move. If no such entry exists, zero currently selects the empty dictionary. Allowing another source to occupy zero can change that meaning even though the outside route still maps zero to zero. The allocator therefore holds zero out only in the latter case.

[NJPinnedStudy](../Experiments/NJPinnedStudy.lean) varies both flags independently and increases the offered pool through six slots in [NJPinned](Data/NJPinned.csv). A route computed from an undersized list is only a partial pairing and cannot be emitted as a complete allocation. Reject that case or arrange more slots. Reproduce with `lake exe AllocationFileStudy NJPinned | cmp - Research/Data/NJPinned.csv`.

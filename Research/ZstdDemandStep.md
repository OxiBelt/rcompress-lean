# Exact backward semantics for offset values

## Recover the offset interpretation

Use the five [operation inverses](ZstdRepeatInverse.md)
according to the requested distance d, encoded value v and
whether there are preceding literals. With positive literals
values one, two and three keep, swap and rotate. Without
literals they swap, rotate and use predecessor insertion.
The explicit value is d+3 with d positive. All other values
fail.

[DemandStep](../RCompress/Formats/Zstd/Reverse/DemandStep.lean) proves agreement with the original declarative
transition and the separate forward alias enumerator. It
also proves that one bit of literal status suffices for
the inverse. This means a reverse parser can postpone
the choice of status until it encounters a literal or
the previous copy. The exact count is still needed by
entropy pricing.

## Controls

[YStepStudy](../YStepStudy.lean) checks 121,500 combinations with preceding counts
zero, one and 131,071, values zero through eight, distances
zero through five and several outgoing patterns. Exactly
4,743 hold. The additional initial-history column checks
each pattern and distance once against (1,4,8).
Reproduce [YStep](Data/YStep.csv) with `lake exe YStepStudy | cmp - Research/Data/YStep.csv`. Testing the relation does
not establish that a history is available in a concrete
block. Execution validity is separate.

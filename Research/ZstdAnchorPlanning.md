# Complete the byte certificate with a five-state fallback

## Complete selection for one fixed parse

Use the [byte certificate](ZstdAnchorEvidence.md) first.
When it fails, run the [weighted recurrence](SequenceWire.md)
and select the lowest-cost label across every allowed
terminal history. A valid expansion supplies a feasible
explicit assignment, so the empty result of a generic
optional selector cannot occur in this use.

[AnchorPlanning](../RCompress/Formats/Zstd/Reverse/AnchorPlanning.lean) proves a forward realization and minimum payload
length over all assignments for the given parse. The
fallback retains at most five labels, with additional
storage for traceback. Its work is linear in requests
with bounded branching per label under the earlier
transition model. The certificate may require another
pass through the lengths and offsets.

## Exact byte ties are observable

[YFastStudy](../YFastStudy.lean) compares the hybrid result, the full recurrence
and enumeration on 46,590 parses. Exactly 98 invoke
fallback. There are 866 outputs paying more offset
bits for the same serialized byte count and 556 different
terminal histories. Reproduce [YFast](Data/YFast.csv) with `lake exe YFastStudy | cmp - Research/Data/YFast.csv`.

The hybrid can be used when byte count matters and
the final repeat state is free. A caller preserving a
specific endpoint should retain the existing constrained
optimizer. For a multi-block price objective, the effect
of the new history on later commands remains relevant.

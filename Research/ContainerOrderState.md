# Five states for the resource order language

The [frame processor](ContainerFrameFeed.md)
can dispatch located chunks one at a time. After
erasing padding, project each other chunk to an
event. The ordering clauses of [RFC 9841 §8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12)
constrain resource parts and the immediate neighbors
of metadata. Which distinctions survive an arbitrary
packet cut?

[StreamOrder](../RCompress/Formats/Container/StreamOrder.lean) keeps four live modes. The ready mode can
start a resource. A completed resource additionally
admits immediately following footer metadata. A
pending metadata header requires a resource start.
An open multipart resource accepts a middle or
last part and retains its unfinished status on
an unrelated event. An impossible continuation
moves to rejection. For example, a metadata header
inside an open resource is already impossible.
Waiting for the following event delays that decision.

## Exact scope

The recognizer accepts at finalization precisely
in the two finished modes. It refines the independent
order predicate. Five representative histories have
pairwise distinct observations under the chosen
test suffixes. Any code preserving all suffix
decisions must separate them. The explicit modes
and rejection attain the bound. One event transition
suffices per nonpadding chunk. Extra counting work
may be requested separately.

This minimum does not include a requirement that
any resource occur. An empty event string passes
ordinary order. The real profile still has to
check resource count, footer, directory and
execution. A port should only apply this small
state estimate to the order component.

[OOrderStudy](../OOrderStudy.lean) enumerates all strings through length six
over seven events. Of 137,257 cases, 1,633 are
valid at end of input, 1,727 are incomplete but
still viable, and 133,897 have failed. At length
six all five modes are observable by suffixes.

Replay [OOrder](Data/OOrder.csv) with `lake exe OOrderStudy | cmp - Research/Data/OOrder.csv`.

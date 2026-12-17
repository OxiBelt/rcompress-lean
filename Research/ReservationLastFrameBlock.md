# Skip the final Zstandard history update

[FrameScheduled](../RCompress/Algorithms/Reservation/FrameScheduled.lean) distinguishes a terminal list element from a nonterminal one. Return its bytes and updated tracks immediately when the tail is empty. There is then no later block that could read a newly materialized suffix. Otherwise push one batch and recurse on a strictly shorter list using the live-state theorem.

Use this optimization after the frame parser has established the boundary. A packet cut by itself supplies no evidence of finality. No claim is made about eliding checksum or output traffic. [NZReplayStudy](../Experiments/NZReplayStudy.lean) compares option-valued payloads for short, repeated and malformed lists across both reach rules and dictionary conditions in [NZReplay](Data/NZReplay.csv). Reproduce with `lake exe ScheduledFrameStudy NZReplay | cmp - Research/Data/NZReplay.csv`.

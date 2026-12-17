# Carry a frame allowance across history transfers

[FrameCursor](../RCompress/Algorithms/Reservation/FrameCursor.lean) maintains an invariant relating logical bytes delivered plus remaining credit to the initial limit. Each successful block emits no more than its available credit. Move its length from remaining credit to logical position, and push its bytes into the history in one batch. The original ceiling remains fixed. Recomputing a smaller ceiling from remaining output could drop a distant source just before a short final copy.

The proof carries a mathematical prefix. Execution needs the position, residual budget, entropy state, controller and physical ring. [NZNextStudy](../Experiments/NZNextStudy.lean) checks the full suffix, capacity and credit after each successful transition in [NZNext](Data/NZNext.csv). Reproduce with `lake exe ScheduledFrameStudy NZNext | cmp - Research/Data/NZNext.csv`.

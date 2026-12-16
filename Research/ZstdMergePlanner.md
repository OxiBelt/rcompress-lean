# Recover selected prices from tokens alone

## A planner contract

[MergePlanner](../RCompress/Formats/Zstd/Reverse/MergePlanner.lean) requires a planner to return only legal within-cap
normal tokens, and its projected prices to equal the
independent physical frontier. The exhaustive oracle
satisfies this contract. So does the existing bounded
solver followed by extraction of the token lists alone.

For each selected parse, the normality theorem excludes
every adjacent equal-distance copy. Deterministic
pricing cannot increase its cost, and direct periodic
execution cannot increase the number of issues. Since
the original price was minimal, the two inequalities
are equalities. A future planner can therefore send
the writer a token list without an offset traceback.

## Where equality was checked

[UAnswerStudy](../UAnswerStudy.lean) compares the original solver and token-only
recovery across 30 requests. All 42 results retain
their two coordinates. The experiment also checks the
tag lists, payload bytes and final repeat triples, with
no changes observed. Only price equality is proved by
this module. Reproduce [UAnswer](Data/UAnswer.csv) with `lake exe UAnswerStudy | cmp - Research/Data/UAnswer.csv`.

The adapter still runs the original search internally.
Discarding its result fields at the boundary does not
remove its internal storage costs. A planner using the
optimized grammar directly can avoid more work.

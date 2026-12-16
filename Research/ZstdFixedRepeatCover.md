# At most twenty requirements fit one history

## Reverse the query

Rather than scanning a [cubic alphabet](ZstdDemandAlphabet.md),
fix a concrete entering history and the incoming literal
status. Enumerate only potentially matching records. Identity
has eight choices, one fixed or open possibility per field.
Each nonidentity tag requires one particular field, leaving
four combinations. In the fresh predecessor case there is
no candidate if the incoming first slot is at most one.

[FixedRepeatCover](../RCompress/Formats/Zstd/Reverse/FixedRepeatCover.lean) proves coverage and the sixteen or twenty entry
limit before removing redundant swaps. This bound requires
a known entering history. It does not limit all intermediate
rows of a backward parser with unknown history. Candidate
lists may include elements outside a restricted alphabet.

## Controls

[YRootStudy](../YRootStudy.lean) filters all 2,529 domain records for distances one
through eight at six repeat triples and three literal counts.
The initial (1,4,8) accepts sixteen at zero and twenty with
positive counts. The triple (1,1,1) accepts twelve at
zero and sixteen otherwise. Reproduce [YRoot](Data/YRoot.csv) with `lake exe YRootStudy | cmp - Research/Data/YRoot.csv`.

The fixed-history query suggests a small inverted lookup
for known block starts. The actual aggregate size still
depends on the entropy, prices and schedule dimensions.

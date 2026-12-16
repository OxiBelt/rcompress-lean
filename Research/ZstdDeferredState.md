# Settle one pricing record under many entering histories

## Inductive balance

The [local transition](ZstdDeferredPosition.md) deducts
the originally charged offset value and pays for entries
resolved on this step. Over any suffix, add all explicit
offset charges back to its running total. This recovers
the old compact total plus every settled offset payment.
Closing the two records adds the same length and
header charges. Only the outstanding offset evaluation
depends on the starting anchor.

[DeferredState](../RCompress/Formats/Zstd/Reverse/DeferredState.lean) proves this identity on arbitrary token lists
and equality of complete pre-closure records at any
two initial histories. It does not require identical
terminal histories for different inputs. A multi-query
planner could reuse the pre-closure search for several
initial states if its pruning also preserves them all.

[UStateStudy](../UStateStudy.lean) exercises 108 starting histories on each of
24 records. For 128 commands and the nonuniform
literal mode the same record closes at five scaled
prices between 2,765 and 2,769. Reproduce [UState](Data/UState.csv)
with `lake exe UStateStudy | cmp - Research/Data/UState.csv`. The differences come from the inherited
state. The cost of repeated closure and storing
candidate records still matters.

# Stop at the first empty learned horizon

Capture one book, a layout, the exact support mask, a shortened
window and the fixed block charge. Initialize the terminal row
before looking for empty history. For nonempty input a zero
bitmap excludes a transition at every remaining position. The
[short-ring invariant](DeflateLearnedTerminal.md) and induction
on remaining input justify returning an empty answer immediately.
[LearnedBound](../RCompress/Formats/Deflate/Learned/LearnedBound.lean) handles empty input without relying on any stored slot.

[JCutoffStudy](../JCutoffStudy.lean) uses unsupported prefixes and supported zero tails at
depth zero, varying both length and alphabet. A 775-byte request
with a final unsupported symbol costs 258 rows in the original
horizon experiment. Empty, literal-only, length-three and length-
sixteen models spend 0, 1, 3 and 16 rows respectively. The dense
book represents the entire source and spends 775 rows. Reproduce
[JCutoff](Data/JCutoff.csv) with `lake exe JCutoffStudy | cmp - Research/Data/JCutoff.csv`.

Here the radius is deliberately computed without looking at graph
depth. A depth-aware optimizer could infer literal-only behavior
for these particular requests. Results quantify the effect of
alphabet information alone. Do not generalize the reductions to
dense books or arbitrary inputs.

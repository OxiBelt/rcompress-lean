# A box of incoming price contexts

## Compare future prices, not just keys

At source position i a continuation can contain at most i
literal tokens, floor(i/3) copy tokens and at most i literals
adjacent to the first pending match. For a conservative
initial model, take these three bounds independently.
Require matching raw or nonempty status. At each triple,
compare the committed charge plus both future header rises
and the delayed literal-length fee using the existing
two-class label order. The common raw-literal payments,
initial fee and like-for-like added token costs cancel.

[PriceContext](../RCompress/Formats/Zstd/Joint/PriceContext.lean) proves a reflexive and transitive relation extending
the existing equality-based coding order. The zero context
bounds both terminal charges. An arbitrary triple need not
be realizable. In particular a later mismatch in this
order does not imply an actual worse complete parse. The
definition allows a direct exhaustive control with up to
(i+1)²(floor(i/3)+1) price pairs.

## Examples

[ZBoxStudy](../ZBoxStudy.lean) checks up to ten labels per row for three inputs.
It uses ordered pairs before any decoder-room comparison.
Of 1,876 pairs, 246 pass the original same-state rule and
851 pass the stronger replacement rule. Among labels with
the same terminal status, 169 additional pairs satisfy
only the terminal inequality. Reproduce [ZBox](Data/ZBox.csv) with `lake exe ZBoxStudy | cmp - Research/Data/ZBox.csv`.

The [five-byte key](ZstdPackedPosition.md) remains useful
for a cheap same-state path. The present proof requires
an additional transition-preservation argument before
this preorder can replace the parser's comparison.

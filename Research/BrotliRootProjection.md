# What the third objective must reveal

[MiddleTesting](../RCompress/Formats/Brotli/Snapshots/Order/MiddleTesting.lean) starts with right prior p and the forced extreme points (p+2,0) and (p,4). A middle solution with w ≤ 2 and P ≤ p+2 cannot have P = p, since that would improve the right tie rule. With P = p+1, only w = 2 is compatible with the left rule. With P = p+2 the left result dominates.

The conditional objective need not encode a losing candidate's full price. For example, (62,0) and (62,2) have the same prior width, both qualify and can emit different sizes. A decoder of score bits that invents the missing width is unsound. The projection works because it answers only the actual decision and determines the full point on a strict win.

[MTMiddleStudy](../Experiments/MTMiddleStudy.lean) enumerates abstract qualified points after the strict interior guard in [MTMiddle](Data/MTMiddle.csv). Reproduce with `lake exe RootChoiceStudy MTMiddle | cmp - Research/Data/MTMiddle.csv`.

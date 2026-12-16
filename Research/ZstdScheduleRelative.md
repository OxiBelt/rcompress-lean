# Representing every state price with a common fallback

[ActivationCost](../RCompress/Formats/Zstd/Templates/Schedule/ActivationCost.lean) measures savings relative to the sum of the plain prices. A ticket holds a saving and a reusable path suffix. A profile stores one ticket feasible from all incoming states and one optional improvement for each origin. The effective value is the better of those two entries. An exact profile proves both attainability and a bound against every legal route.

The transfer lemma bounds the effective difference by fourteen. A compact port can exploit a four-bit relative value, provided it handles aging when the common ticket improves. The Lean prototype stores natural numbers and persistent logs. The four-bit result concerns relative byte savings only. Path references and the common absolute saving need their own storage.

[KQGainStudy](../KQGainStudy.lean) records the attaining gain at each origin in [KQGain](Data/KQGain.csv). Reproduce with `lake exe KQGainStudy | cmp - Research/Data/KQGain.csv`.

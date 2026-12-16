# The directed cost of changing a boundary table

[TransferPrice](../RCompress/Formats/Zstd/Templates/Schedule/Robust/TransferPrice.lean) writes H(t) for the cost of installing t, with H(empty)=0. Define D(s,t) as zero on equal states and H(t) otherwise. The asymmetric fee obeys

```text
D(s,t) + H(s) = D(t,s) + H(t).
```

A plan from t can be replayed from s, changing only its first installation charge. The toll therefore upper-bounds the effect of the incoming state even on a very long continuation. This relies on a single installed book and state-independent job eligibility. Coupled match states require another proof.

[KRFeeStudy](../KRFeeStudy.lean) counts asymmetry before correction and checks the value inequality in [KRFee](Data/KRFee.csv). Reproduce with `lake exe KRFeeStudy | cmp - Research/Data/KRFee.csv`.

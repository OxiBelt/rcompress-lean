# Every listed domain is different

## Check the cubic count really counts sets

The [catalog](ZstdDemandAlphabet.md) uses a product with
one excluded neighbor in each swap family. With distinct
input distances, deleting the selected field removes it
entirely. Each triple determines the enumeration indices
in its own family. Different families have different
tags. [DemandDistinct](../RCompress/Formats/Zstd/Reverse/DemandDistinct.lean) proves both directions of membership, absence
of repetitions and stability under [normalization](ZstdCanonicalLinks.md).
Consequently the list length counts distinct accepted
history sets, even across the tag families.

## The alphabet premise is real

[YDistinctStudy](../YDistinctStudy.lean) checks empty, dense, sparse and repeated input
domains. The repeated list [1,1] gives 69 entries, twenty
structural codes and only sixteen semantic domains. The
three distinct values in [8,4,1,8] give exactly 184 domains
after deduplication. A future table builder should first
deduplicate its alphabet, independently of the requirement
to retain duplicates in actual repeat histories.
Reproduce [YDistinct](Data/YDistinct.csv) with `lake exe YDistinctStudy | cmp - Research/Data/YDistinct.csv`.

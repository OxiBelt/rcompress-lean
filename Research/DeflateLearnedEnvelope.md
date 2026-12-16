# Attain the exact width envelope

Keep the [active starts](DeflateLearnedStarts.md) below the
width and append a single distance of 24,576. Each selected
near distance has strictly smaller charge than the far price
of 28 and strictly lower lane capacity. Within the near set
both coordinates strictly increase. [LearnedEnvelope](../RCompress/Formats/Deflate/Learned/LearnedEnvelope.lean) proves pairwise
incomparability and combines the exact count with the general
upper bound.

[JEnvelopeStudy](../JEnvelopeStudy.lean) compares this construction with using every band
endpoint. Reproduce [JEnvelope](Data/JEnvelope.csv) with `lake exe JEnvelopeStudy | cmp - Research/Data/JEnvelope.csv`. The far_distinct column
reports the survivor count on that alternative endpoint input.
Adding extra candidates can reduce the efficient cardinality
because a cheaper far offer can dominate several near choices.

This is a sharp result for the abstract order. To turn it into
a lower bound for real selection, one must also produce a
history where other distances cannot erase the required classes.

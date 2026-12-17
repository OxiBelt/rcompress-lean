# Keep the HTTP window gate independent of occupancy

[ScheduledProfile](../RCompress/Algorithms/Reservation/ScheduledProfile.lean) prevents a tempting but incorrect optimization. A decoder that allocates zero cells for a zero-byte output must still reject an advertised window above the [HTTP limit](https://www.rfc-editor.org/rfc/rfc9659.html#section-3). Descriptor 104 encodes 8 MiB and passes. Descriptor 105 encodes 9 MiB and fails under the restricted policy. The same empty body passes with a sufficient non-HTTP window limit.

[NZHttpStudy](../Experiments/NZHttpStudy.lean) checks every one-byte descriptor with zero output credit and all two-part cuts separated by an empty packet in [NZHttp](Data/NZHttp.csv). Wide admission of all descriptors is a control on the policy change. Agreement with incremental decoding concerns the final result and says nothing about first-output latency. Reproduce with `lake exe ScheduledZstdStudy NZHttp | cmp - Research/Data/NZHttp.csv`.

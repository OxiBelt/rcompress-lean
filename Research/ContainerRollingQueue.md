# Retain only unread bytes leaving the decoder ring

[DeliveryQueue](../RCompress/Formats/Container/Rolling/DeliveryQueue.lean) supports [continued Shared Brotli extraction](ContainerExecution.md). A content header can request fewer bytes than the compressed reader has already committed. Keeping the whole decoded prefix duplicates bytes already delivered. Keeping an independent queue of every outstanding byte can also duplicate live history.

The representation holds only outstanding bytes that have fallen out of the history window. A front list supplies the oldest bytes and a reversed rear accepts new ones. On an empty queue, store the input directly in the front. Otherwise a reversed append visits the new bytes. Reverse the rear only when the request exceeds the available front. The test uses the requested prefix length, avoiding a full front length scan.

[OEQueueStudy](../Experiments/OEQueueStudy.lean) checks prefix and suffix order, including oversized requests and empty lists in [OEQueue](Data/OEQueue.csv). The rotation bound counts byte elements. Pointer overhead and node allocation need separate implementation estimates. Reproduce with `lake exe ChannelSpanStudy OEQueue | cmp - Research/Data/OEQueue.csv`.

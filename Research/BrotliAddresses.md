# Which Brotli windows preserve every reference address?

The [Zstandard window test](ZstdNeed.md) inverts an admission
inequality. Brotli requires a different question because a legal
distance can be interpreted as a different dictionary address
when the window changes. This study fixes the dictionary,
distance-alphabet mode, literal contexts and command trace.

## Single observation

Let p be the number of previously emitted bytes **after** this
instruction's literals, d the resolved distance, L the shared
LZ prefix length, W the window and M = min(p,W). Following
[RFC 7932 §8](https://www.rfc-editor.org/rfc/rfc7932#section-8)
and [RFC 9841 §3.2](https://www.rfc-editor.org/rfc/rfc9841#section-3.2),
the reference names one of the following.

* If d≤M, use the byte d positions back in output.
* For M<d≤M+L start d−M bytes from the end of the shared prefix.
* At a larger d use transformed word number d−M−L−1 within
  the context's lookup order.

[WindowAddress](../RCompress/Formats/Brotli/WindowAddress.lean)
proves that two window declarations agree on this address iff
they give the same `min(W,min(p,d))`. No assumption about
particular dictionary bytes is needed. If the site was local,
the new window must still admit the local reference. If it
was external, M has to stay fixed. These arithmetic statements
also handle zero distance, although replay rejects that input.

## Collapse a complete list

Compute `N = max min(p_i,d_i)`, using zero for no references.
For original W and proposed V, the *entire* address trace is
preserved iff

```text
min(W,N) = min(V,N)
```

Hence when N≤W every V≥N is possible. When N>W the only
possible V is W, even for an attempted enlargement. This
occurs exactly when some position and distance both exceed
the original window. The least numerical value is min(W,N).
A tail scan uses two comparisons per reference, a running
maximum and the already available position and distance.
Summaries join by maximum even across separate meta-blocks.
Use absolute positions, including prior block output.

[WindowFloor](../RCompress/Formats/Brotli/WindowFloor.lean)
inverts `window = 2^WBITS − 16`. At required size m the least
legal exponent is `max(10,1+floor(log₂(m+15)))`.
For min(W,N) this cannot exceed the source exponent. Keep
the original large-window flag. Switching it can change
distance code descriptions even when W stays constant.
See [RFC 7932 §9.1](https://www.rfc-editor.org/rfc/rfc7932#section-9.1)
and [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6).

[AddressCopy](../RCompress/Formats/Brotli/AddressCopy.lean)
proves exact equality of the copy and instruction functions
and their semantic relations under this condition. This
includes rejection, recent-distance updates and the
[shared-copy interpretation](BrotliHistory.md). A final
insertion contributes no distance.

## Counterexample and experiments

[AddressExample](../RCompress/Experiments/AddressExample.lean)
shows the distinction between address and byte preservation.
At position 1009 with distance 1009, window 1008 selects one
byte of shared prefix and then the start of the history.
Window 2032 selects only history. An all-zero prefix and
history yield identical output. A one in the prefix exposes
the difference. With no shared prefix, changing the same
windows at position 3000 and distance 2036 also changes a
transformed word ID from 1027 to 3. The address guarantee is
sufficient for a content-independent substitution. Do not
infer that every other substitution changes the bytes.

Run `lake exe AddressStudy`. [The oracle](Data/BAddress.txt)
enumerates 462,592 small address decisions using literal
source selections and checks all 456,756 ordinary and
large-window exponent comparisons around legal thresholds.
Each shared-prefix length case includes 8,064 byte replay
comparisons, 5,034 of which preserve addresses. All those
results agree. Unlike the explicit zero witness, this
varied-byte sample gave no successful accidental equality
after an address change. These are copy-level and trace-level
results. A complete rewriter still needs the actual command
parser, alignment repair and end padding.

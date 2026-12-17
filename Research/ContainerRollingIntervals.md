# Use clipped output intervals across preview boundaries

[OutputInterval](../RCompress/Formats/Container/Rolling/OutputInterval.lean) uses half-open intervals of the logical committed output X. Write X[a,b) for the prefix through b after dropping a bytes. This definition automatically clips both endpoints. A caller can already have seen part of an unfinished raw field or literal insertion, so a can exceed the committed length.

Suppose the oldest readable position advances from u to v. Given previous claim s and current demand k, join the saved X[s,u) with X[max(s,u), max(v,s+k)). Splitting after k bytes gives X[s,s+k) and X[s+k,v). If the demand exceeds committed output, a separate preview proof supplies any missing bytes.

[OEIntervalStudy](../Experiments/OEIntervalStudy.lean) explores cuts, empty intervals and overlap in [OEInterval](Data/OEInterval.csv). Treat all subtractions as saturating and check additions before representing these positions in fixed words. Reproduce with `lake exe ChannelSpanStudy OEInterval | cmp - Research/Data/OEInterval.csv`.

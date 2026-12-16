# Two endpoint prices suffice

[WindowEndpoints](../RCompress/Formats/Deflate/Coupled/WindowEndpoints.lean) prices residual zero at 11 bytes, 1 through 10 at
12 bytes and all others at 13 bytes. The residual is the
distance to the nearest compact start. The central compact
interval runs from 103 through 138. An eligible-start
interval of span at most 14 cannot straddle that entire
central interval. If an interior point is compact, an endpoint
is compact too. In the remaining gaps, distance to the nearer
end has a minimum at an endpoint. Empty source uses [0,241].

[KNOriginStudy](../KNOriginStudy.lean) independently filters all 242 windows on each extremal
pair and minimizes tier size. In [KNOrigin](Data/KNOrigin.csv), a fixed endpoint is
optimal 3,335 times, costs one extra byte 380 times and costs
two extra bytes 20 times. The totals agree for either side,
although the losing inputs differ. Each template has the same
payload size on a given source. This justifies pricing only
its lead. Reproduce with `lake exe KNOriginStudy | cmp - Research/Data/KNOrigin.csv`.

# A lower bound from all the memory invoices

[MemoryLower](../RCompress/Algorithms/Reservation/MemoryLower.lean) bounds each positive edge by yd ≤ a(x+1)+d. The sum of all predecessor capacities equals the sum S of the destinations less the last capacity v. Consequently dS ≤ a(S−v)+(a+d)L. Rearrangement gives the claimed bound with natural subtraction. For inverse histories satisfying d ≤ a the [opposite estimate](ReservationInvoices.md) also holds. With fixed a > d, a logarithmic number of events confines the error from the leading linear term to logarithmic size.

[NOBaseStudy](../Experiments/NOBaseStudy.lean) enumerates all accepted schedules through eleven for each selected budget in [NOBase](Data/NOBase.csv). The aggregate lower bound includes policies chosen with full knowledge of the horizon. It makes no independence assumption about the successive allocations. Reproduce with `lake exe GrowthBinaryStudy NOBase | cmp - Research/Data/NOBase.csv`.

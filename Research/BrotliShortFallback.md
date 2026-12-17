# No-growth installation under finite support

[ShortBuilder](../RCompress/Formats/Brotli/Snapshots/Order/ShortBuilder.lean) checks row length, then invokes the capped online support builder before subset allocation. If support exceeds 16 or the row is too long, keep the raw array. Otherwise choose a book and period and compare the result to the raw cost. The no-growth bound holds for arbitrary menu generation. The stronger optimality comparisons use the specified complete menus.

The raw bound measures retained stamp bytes. During selection the sample, order table, candidates and original row can coexist. These extra costs remain separate. A caller needing predictable setup should bound the menu and use the finite-menu guarantee.

[MPRescueStudy](../Experiments/MPRescueStudy.lean) compares the complete menu and powers on structured rows through length 32,769. [MPRescue](Data/MPRescue.csv) includes the refusal paths for 17 and 31 distinct stamps. Reproduce with `lake exe TailLayoutsStudy MPRescue | cmp - Research/Data/MPRescue.csv`.

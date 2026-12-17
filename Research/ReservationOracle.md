# Exact small-instance reservation oracle

[OracleMinimum](../RCompress/Algorithms/Reservation/OracleMinimum.lean) filters all generated shapes by every positive demand. It does not invoke the local endpoint check or prune by prefix optimality. Both existence and completeness use the declarative feasibility relation. Uniqueness makes the returned plan itself an exact comparison target, including all of its intermediate capacities.

[NLOracleStudy](../Experiments/NLOracleStudy.lean) evaluates seven rational profiles and ceilings zero through thirteen in [NLOracle](Data/NLOracle.csv). The schedule column lists the actual ascending capacities. The empty plan at ceiling zero is a successful result and is different from the absence of any feasible plan. Reproduce with `lake exe ReservationLimitsStudy NLOracle | cmp - Research/Data/NLOracle.csv`.

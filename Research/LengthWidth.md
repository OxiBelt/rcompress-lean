# Exact fixed-width storage for successful histories

[SuccessWidth](../RCompress/Algorithms/Checkpoint/Variable/SuccessWidth.lean) combines minimal fixed key information with the geometric bound. A fixed representation can reserve a revision-independent position for every possible code under the same parse and parameters. It must still identify or share the parameters separately. There is no cross-parse numbering claim.

[NGWidthStudy](../Experiments/NGWidthStudy.lean) compares a known full window to unknown original length for single-byte copies and empty traces in [NGWidth](Data/NGWidth.csv). The observed overhead is either zero or one. Sparse distant reads can still cost far less than storing the entire chronological source. Reproduce with `lake exe VariableSuccessStudy NGWidth | cmp - Research/Data/NGWidth.csv`.

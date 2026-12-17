# Check membership by reconstruction and re-encoding

[PacketLanguage](../RCompress/Algorithms/Checkpoint/Variable/PacketLanguage.lean) first checks the promised width. It builds a candidate from the parsed packet and requires the resulting encoding to equal the original input exactly. The forward direction of the theorem presents this candidate as a witness. The reverse direction relies on packet stability and the ordinary delivery theorem.

[NGVerifyStudy](../Experiments/NGVerifyStudy.lean) exhausts each stated width in [NGVerify](Data/NGVerify.csv). The empty-trace profile with reach two uses 17 bits, of which 65,793 patterns are realized out of 131,072. The other 65,279 are rejected. Re-encoding has an explicit validation cost. Membership alone does not detect transformations between two valid codewords. Reproduce with `lake exe VariableBytesStudy NGVerify | cmp - Research/Data/NGVerify.csv`.

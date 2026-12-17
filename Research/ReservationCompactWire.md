# Produce legal streams with arbitrary nonterminal packet size

[CompactExamples](../RCompress/Algorithms/Reservation/CompactExamples.lean) uses the existing legal nonterminal raw-block sequence for each of the first two packets. The first contains the window field. The second begins on a byte boundary and can include as many legal blocks as needed. A final byte of value three encodes the last empty meta-block followed by six zero bits. The proof derives the cursor after each packet and checks the end condition.

This avoids assuming a single arbitrarily large meta-block. The free payload length belongs to a delivery unit. The raw writer splits it across blocks of at most 65,536 bytes. [OCWitnessStudy](../Experiments/OCWitnessStudy.lean) exercises packet boundaries and the empty second packet in [OCWitness](Data/OCWitness.csv). Reproduce with `lake exe CompactReaderStudy OCWitness | cmp - Research/Data/OCWitness.csv`.

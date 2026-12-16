# Invert the three-byte projection

[NibbleClass](../RCompress/Formats/Deflate/Coupled/NibbleClass.lean) uses zero-based offsets. Let l, m and r denote unsigned
bytes 7, 8 and 9. A subset of m values identifies the origin
directly, including the irregular endpoints. The executable
function `immediate` specifies that subset.

After these cases, if m modulo 64 is 59, use
146 + 4(r − 72) + floor(m / 64). Otherwise consult l.
For m from 160 to 170 inclusive, use 11 + 8(m − 160) +
floor(l / 32). The two middle ranges for m equal to 116
or 244 use l + 11. The remaining ambiguous m values
189, 231 and 239 have explicit branches in `fromLeft`.

This inversion assumes a catalogue member. On arbitrary
input the arithmetic can give a wrong origin or a sentinel.
Use bounded reads, check the origin, reconstruct the complete
lead and verify its bytes before committing. [KNClassStudy](../KNClassStudy.lean) records
the three-byte key and probe path in [KNClass](Data/KNClass.csv). Reproduce with `lake exe KNClassStudy | cmp - Research/Data/KNClass.csv`.

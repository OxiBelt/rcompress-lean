# Packing the representatives themselves

[PackedPalette](../RCompress/Formats/Brotli/Snapshots/PackedPalette.lean) applies the same bit-field packing to the representative array. The maximum significant value in the row bounds every entry, so converting the loaded natural back to UInt64 is exact. The label order must remain synchronized with the representative order. The label lookup and representative lookup remain dependent.

This is minimal width for retaining the numerical stamp values in a uniform field. Encoding them in another basis, exploiting constant bits or using nonuniform fields could reduce storage further. A packed entry adds another extraction and may cross several bytes. The byte and probe costs should remain separate when selecting an implementation.

[MKFieldStudy](../Experiments/MKFieldStudy.lean) records all 21 nonempty standard rows in [MKField](Data/MKField.csv). Its reported payload excludes table descriptors and the dictionary bytes. The two read spans are logical byte counts and are not hardware timing measurements. Reproduce with `lake exe PaletteLayoutsStudy MKField | cmp - Research/Data/MKField.csv`.

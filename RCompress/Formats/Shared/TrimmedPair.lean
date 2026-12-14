import RCompress.Formats.Shared.DictionarySuffix

namespace RCompress.Shared
open Wire Brotli Retention

variable {s : Standard} {large : Bool} {f : File} {p : Report} {w : Window}
  {dict xs out : Bytes} {k limit : Nat}

theorem trimmed_pair (wire : File.WireWord large f dict)
    (cert : Certificate s.context (f.compile s) true xs out p)
    (allows : p.Admits (f.compile s) true w k)
    (credit : out.length ≤ limit) (lanes : Nat) :
    ∃ change, File.cut dict k = some change ∧ change.front.length ≤ 11 ∧
      (change.apply dict).length + (f.lz.length-k) ≤ dict.length ∧
      (p.annotate xs w lanes).length = p.price xs w ∧
      decompress s large dict limit xs = some out ∧
      decompress s large (change.apply dict) limit (p.annotate xs w lanes) = some out := by
  have short : k ≤ f.lz.length := by simpa [File.compile] using allows.2.2.1
  obtain ⟨patch,created,eq,low,_,fee⟩ := File.exact_cut wire short
  obtain ⟨valid,size⟩ := cert.target allows lanes
  refine ⟨patch,created,low,fee,size,
    decompress_iff.mpr ⟨credit,f,wire,cert.initial⟩,?_⟩
  rw [eq,via_file _ (File.trim_valid wire.1 short),inflate,File.trim_compile]
  exact decode_iff.mpr ⟨credit,valid⟩

end RCompress.Shared

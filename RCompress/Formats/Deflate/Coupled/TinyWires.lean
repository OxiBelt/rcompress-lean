import RCompress.Formats.Deflate.Coupled.ShortDecode

namespace RCompress.Deflate.Coupled
open LZ RCompress.Deflate.Learned

def samples : List (Model × UInt8) :=
  (List.finRange 24).map (fun j => (Catalogue.book j,Catalogue.byte j)) ++
  (List.range' 249 7).map (fun i => (taller,UInt8.ofNat i)) ++
  (List.range' 241 15).map (fun i => (wider,UInt8.ofNat i)) ++ [(smaller,253)]

theorem legal {b : Model} {x : UInt8} (hit : (b,x) ∈ samples) : Carries b x := by
  simp only [samples,List.mem_append,List.mem_map,List.mem_range'_1,List.mem_singleton] at hit
  rcases hit with ((⟨j,_,eq⟩|⟨i,lo,eq⟩)|⟨i,lo,eq⟩)|eq
  · cases eq
    exact (Catalogue.widths j).1
  · cases eq
    exact (tall_price (by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)];omega)).1
  · cases eq
    exact (wide_price (by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)];omega)).1
  · cases eq;exact smaller_spec.1

theorem replay {b : Model} {x : UInt8} (hit : (b,x) ∈ samples)
    {head : Gzip.Header} (ok : head.Valid) (level : Nat) :
    let raw := b.raw [.lit x]
    inflate 1 raw = some [x] ∧
    Gzip.decode 1 (Gzip.wrap head [x] raw) = some [x] ∧
    Zlib.decode none 1 (Zlib.wrap none level [x] raw) = some [x] := by
  have on := legal hit
  have ⟨gz,zz,_⟩ := wrappers (realize on) ok level
  exact ⟨inflate_iff.mpr ⟨Nat.le_refl _,Model.stream (support.mpr on)
    (literals limits [] [x])⟩,gz,zz⟩

end RCompress.Deflate.Coupled

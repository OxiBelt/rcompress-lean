import RCompress.Formats.Brotli.Reference.CapacityGap

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

structure Beyond (s : Standard) (large : Bool) (file : Shared.File)
    (n id : Nat) (out : Bytes) : Prop extends SourceHit s large file n id out where
  far : ordinaryMax < address file id

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat}
  {out : Bytes} {ds : List Dictionary}

theorem rawCapacity (h : Beyond s large file n id out) :
    ∃ ds, (file.compile s).order 0 = some ds ∧ ds.length ≤ 64 ∧
      (∀ d ∈ ds, wellFormed d) ∧ id < mass n ds ∧
      ds.Perm (file.tables.dictionaries s) := by
  obtain ⟨ds,got,_,cap,good⟩ := Shared.File.compiled_valid (s := s) h.valid (by decide : 0 < 64)
  obtain ⟨ts,eq,hit⟩ := h.lookup
  obtain ⟨us,other,perm⟩ := Shared.File.order s h.valid (by decide : 0 < 64)
  rw [got] at eq other
  cases eq;cases other
  exact ⟨ds,got,cap,good,(staticBounds hit h.high good).1,perm⟩

theorem minimumPrefix (h : Beyond s large file n id out) : 2097241 ≤ file.lz.length := by
  obtain ⟨ds,_,cap,good,index,_⟩ := rawCapacity h
  have upper := limit n good
  have lower := h.far
  unfold address ordinaryMax at lower
  omega

theorem structureNear (h : Beyond s large file n id out) (near : file.lz.length < 2300000) :
    file.tables.map.pairs.length = 64 ∧
    ∃ d ∈ file.tables.dictionaries s, Full n d := by
  obtain ⟨ds,_,cap,good,index,perm⟩ := rawCapacity h
  have upper := limit n good
  have lower := h.far
  unfold address ordinaryMax at lower
  constructor
  · rw [← List.length_map (f := resolve (file.tables.words.map Words.expand).toArray
      (file.tables.recipes.map Recipes.expand).toArray s)]
    change (file.tables.dictionaries s).length = _
    rw [← perm.length_eq]
    omega
  · apply Classical.byContradiction
    intro no
    have all : ∀ d ∈ ds, ¬Full n d :=
      fun d mem high => no ⟨d,perm.mem_iff.mp mem,high⟩
    have few := lowMass good all
    unfold almost at few
    omega

theorem allFull (h : Beyond s large file n id out) (near : file.lz.length < 2097241+32768) :
    ∀ d ∈ file.tables.dictionaries s, Full n d := by
  obtain ⟨ds,_,cap,good,index,perm⟩ := rawCapacity h
  have lower := h.far
  unfold address ordinaryMax at lower
  intro d hit
  apply Classical.byContradiction
  intro no
  have deficit := deficit good (perm.mem_iff.mpr hit) no
  unfold fullCapacity at deficit
  omega

end Boundary

end RCompress.Brotli.Singleton

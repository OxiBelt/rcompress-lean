import RCompress.Formats.Deflate.Coupled.NibbleHeader

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

theorem atIndex (a : Window) {i : Nat} (hi : i ≤ 256) :
    width (widths a) i = if a.val ≤ i ∧ i < a.val+15 ∨ i = 256 then 4 else 0 := by
  simp only [width,widths,List.getElem?_append,List.getElem?_replicate,List.length_append,
    List.length_replicate,List.getElem?_singleton]
  repeat' first | omega | split | rfl

theorem shape (a : Window) :
    Fits (widths a) 15 ∧ Legal .complete (widths a) [0] := by
  have len : ∀ w ∈ widths a, w ≤ 15 := by
    simp only [widths,List.mem_append,List.mem_replicate,List.mem_singleton]
    omega
  have eq : used (widths a) 15 = 2^15 := by
    rw [← mass_sum len]
    simp [widths,List.map_replicate,List.sum_replicate_nat,scaledUnit]
  refine ⟨⟨Nat.le_of_eq eq,len⟩,?_,.inr (.inl eq),by decide⟩
  rw [atIndex _ (Nat.le_refl _),ite_eq_left (Or.inr rfl)]
  decide

def books (a : Window) : Books := ⟨widths a,[0],(shape a).1,by decide⟩

theorem header (a : Window) : HeaderSpec .complete (books a) (fields a) :=
  .trees (meta_encoding.mpr ⟨(tier a).valid,rfl⟩) (dimensions a).1 rfl (applied a) (shape a).2

def model (a : Window) : Learned.Model := ⟨books a,fields a,header a⟩

def Within (a : Window) (xs : Bytes) := ∀ x ∈ xs, contains a x

theorem ready {a : Window} {xs : Bytes} (ok : Within a xs) :
    (model a).Supported (xs.map Token.lit) := by
  refine ⟨(model a).end_present,?_⟩
  intro t mem
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  change 0 < width (widths a) x.toNat
  rw [atIndex _ (by have := x.toNat_lt;omega),ite_eq_left (by exact Or.inl (ok x hit))]
  decide

end RCompress.Deflate.Coupled.Nibble

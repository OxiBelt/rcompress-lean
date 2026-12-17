import RCompress.Formats.Zlib.Preset.KeyRestoration

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def Outputs (t : Task) (w k : Nat) (xs : List Image) (y : Bytes) :=
  ∃ a ∈ xs, t.Admits w k (a.history w) y

def Keys (t : Task) (w k : Nat) (xs : List Image) (z : Bytes) :=
  ∃ a ∈ xs, (∃ y, t.Admits w k (a.history w) y) ∧ key t (a.history w) = z

variable {t : Task} {w k : Nat} {xs : List Image} {body y z u : Bytes}

theorem image (form : Represents t body) :
    Outputs t w k xs y ↔ Possible (Catalogue.cached w k body) xs y := by
  simp only [Outputs,Possible,Catalogue.cached,direct form]

theorem result (ok : Keys t w k xs z) :
    ∃ x, Outputs t w k xs x ∧ restore t w k z = some x := by
  obtain ⟨a,mem,⟨x,valid⟩,rfl⟩ := ok
  exact ⟨x,⟨a,mem,valid⟩,recover valid⟩

theorem source (ok : Outputs t w k xs y) :
    ∃ x, Keys t w k xs x ∧ restore t w k x = some y := by
  obtain ⟨a,mem,valid⟩ := ok
  exact ⟨_,⟨a,mem,⟨y,valid⟩,rfl⟩,recover valid⟩

theorem injective (a : Keys t w k xs z) (b : Keys t w k xs u)
    (eq : restore t w k z = restore t w k u) : z = u := by
  obtain ⟨p,_,⟨x,valid⟩,rfl⟩ := a
  obtain ⟨q,_,⟨y,other⟩,rfl⟩ := b
  rw [recover valid,recover other] at eq
  exact (uniqueOutput valid other).mp (Option.some.inj eq)

theorem characterize :
    Outputs t w k xs y ↔ ∃ x, Keys t w k xs x ∧ restore t w k x = some y := by
  refine ⟨source,?_⟩
  rintro ⟨x,valid,h⟩
  obtain ⟨out,ok,yes⟩ := result valid
  have eq := Option.some.inj (h.symm.trans yes)
  exact eq.symm ▸ ok

end Project

end Catalogue

end RCompress.Zlib.Preset

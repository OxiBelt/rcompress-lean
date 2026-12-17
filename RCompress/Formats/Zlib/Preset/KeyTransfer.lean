import RCompress.Formats.Zlib.Preset.AcceptedKeys

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

/-- Relate two result predicates by a partial but exact reconstruction
    on the valid keys. No obligation is imposed on unaccepted keys. -/
structure Maps (p q : Bytes → Prop) (restore : Bytes → Option Bytes) : Prop where
  total : ∀ x, p x → ∃ y, q y ∧ restore x = some y
  onto : ∀ y, q y → ∃ x, p x ∧ restore x = some y
  distinct : ∀ x y, p x → p y → restore x = restore y → x = y

def resolve (read : Bytes → Option Bytes) : Answer → Answer
  | .absent => .absent
  | .ambiguous => .ambiguous
  | .single z => Answer.absent.add (read z)

theorem mapped {p q : Bytes → Prop} {read : Bytes → Option Bytes} {a : Answer}
    (exact : a.Exact p) (r : Maps p q read) : (resolve read a).Exact q := by
  cases a with
  | absent =>
    intro y hit
    obtain ⟨x,mem,_⟩ := r.onto y hit
    exact exact x mem
  | ambiguous =>
    obtain ⟨x,y,h,j,ne⟩ := exact
    obtain ⟨a,ha,l⟩ := r.total _ h
    obtain ⟨b,hb,m⟩ := r.total _ j
    refine ⟨a,b,ha,hb,fun eq => ne (r.distinct _ _ h j ?_)⟩
    rw [l,m,eq]
  | single z =>
    obtain ⟨y,mem,eq⟩ := r.total z ((exact z).mpr rfl)
    rw [resolve,eq,Answer.add]
    intro x
    constructor
    · intro hx
      obtain ⟨u,hu,hit⟩ := r.onto x hx
      rw [(exact u).mp hu,eq] at hit
      exact (Option.some.inj hit).symm
    · rintro rfl;exact mem

theorem realized (t : Task) (w k : Nat) (xs : List Image) :
    Maps (Keys t w k xs) (Outputs t w k xs) (restore t w k) :=
  ⟨fun _ => result,fun _ => source,fun _ _ => injective⟩

end Project

end Catalogue

end RCompress.Zlib.Preset

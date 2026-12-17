import RCompress.Formats.Zstd.Catalogue.Allocation.FixedDefault
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def shifted (f : Route) (es : List Entry) := es.map (fun e => assign (f e.slot) e.src)
def FiniteIds (pool : List Nat) := ∀ i ∈ pool, i < 2^32

theorem slots (f : Route) (es : List Entry) :
    (shifted f es).map Entry.slot = (es.map Entry.slot).map f := by
  simp [shifted,List.map_map,Function.comp_def,slotEq]

variable {es : List Entry} {e : Entry} {c : Contract} {f : Route} {pool : List Nat}

theorem destination (listed : e ∈ es) (ok : Injects (es.map Entry.slot) pool f)
    (small : FiniteIds pool) : f e.slot < 2^32 :=
  small _ (ok.2 (List.mem_map_of_mem (List.mem_map_of_mem listed)))

theorem fits (localUse : c.scope = .localUse) (valid : Valid c es)
    (ok : Injects (es.map Entry.slot) pool f) (small : FiniteIds pool) :
    Valid c (shifted f es) := by
  refine ⟨by rw [slots];exact ok.1,?_⟩
  intro dst inBook
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp inBook
  obtain ⟨d,bind⟩ := valid.2 entry mem
  have eq := aliasEq bind.1 (destination mem ok small)
  refine ⟨_,eq,?_,Or.inr (Or.inl localUse)⟩
  rw [slotEq,alias]
  split
  · exact .inl ‹_›
  · exact .inr rfl

theorem prepared {a : Store c} (localUse : c.scope = .localUse) (hit : provision c es = .ok a)
    (ok : Injects (es.map Entry.slot) pool f) (small : FiniteIds pool) :
    ∃ b, provision c (shifted f es) = .ok b :=
  (provisionable ..).mpr (fits localUse ((provisionable ..).mp ⟨_,hit⟩) ok small)

end RCompress.Zstd.Catalogue.Allocation

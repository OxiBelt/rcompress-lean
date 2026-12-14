import RCompress.Formats.Container.DirectorySlice
import RCompress.Algorithms.ContainerBudget

namespace RCompress.Container.Access

def Row.charge (x : Row) := x.header.codec.count.getD x.count
def volume (rs : List Row) := (rs.map Row.charge).sum

theorem prices (cs : List Located) : volume (cs.filterMap actual) = declared cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    have add : declared (x::xs) = x.chunk.value.declared+declared xs := by simp [declared]
    rw [add,← ih,List.filterMap_cons]
    rw [actual]
    cases x.chunk.value <;> simp [Piece.declared,volume,Row.charge]

variable {p : Profile} {a : Array UInt8} {fr : Frame} {rs : List Row} {mode : Bool}

theorem list_eq (physical : p.paddingAfterFooter = false)
    (ok : Structure p fr a.toList) (found : listing p.convention mode a = some (some rs)) :
    fr.entries.filterMap actual = rs := by
  rw [listing_exact physical ok] at found
  exact (Option.map_eq_some_iff.mp (Option.some.inj found)).choose_spec.2

theorem effects (physical : p.paddingAfterFooter = false)
    (ok : Structure p fr a.toList) (found : listing p.convention mode a = some (some rs)) :
    volume rs = declared fr.entries ∧
    rs.map (fun r => (r.header,r.payload a)) = fr.entries.filterMap content ∧
    (∀ r ∈ rs, r.start+r.count ≤ a.size) := by
  rw [← list_eq physical ok found]
  refine ⟨prices _,all ok.1,?_⟩
  intro r hit
  obtain ⟨e,mem,row⟩ := List.mem_filterMap.mp hit
  exact (span ok.1 mem row).2.2.2.1

theorem volume_bound {cs : List Located} (valid : ∀ c ∈ cs, ∃ bs, c.chunk.Word bs) :
    ((cs.filterMap actual).map Row.count).sum ≤ (cs.map (fun c => c.chunk.size)).sum := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons e cs ih =>
    obtain ⟨⟨bs,word⟩,tail⟩ := List.forall_mem_cons.mp valid
    have less := ih tail
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,actual]
    cases item : e.chunk.value with
    | content h raw data =>
      have eq := (Chunk.content_prefix word item).1
      have size := word.length
      rw [eq,List.length_append] at size
      simp only [List.map_cons,List.sum_cons]
      omega
    | _ => exact Nat.le_trans less (Nat.le_add_left _ _)

theorem ordered (physical : p.paddingAfterFooter = false)
    (ok : Structure p fr a.toList) (found : listing p.convention mode a = some (some rs)) :
    rs.Pairwise (fun x y => x.start+x.count ≤ y.offset) := by
  rw [← list_eq physical ok found,List.pairwise_filterMap]
  apply List.Pairwise.imp_of_mem _ ok.1.ordered
  intro e f left right order x u y v
  rw [(span ok.1 left u).2.2.1,(span ok.1 right v).1]
  exact order

end RCompress.Container.Access

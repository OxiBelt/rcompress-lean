import RCompress.Formats.Container.DirectoryRow
import RCompress.Formats.Container.IndexLayout

namespace RCompress.Container.Access

def loop (rev : List Row) : List Entry → Option (List Row)
  | [] => some rev.reverse
  | e::es => do
    let x ← recover e
    loop (x::rev) es

def rows (d : Directory) := loop [] d.entries

def listing (convention : Convention) (promised : Bool) (a : Array UInt8) :
    Option (Option (List Row)) := do
  let result ← index convention promised a
  match result with
  | none => return none
  | some d => return some (← rows d)

theorem collect {cs : List Located} (sound : ∀ e ∈ cs, ∃ bytes, e.chunk.Word bytes)
    (rev : List Row) :
    loop rev (cs.filterMap Located.entry) = some (rev.reverse++cs.filterMap actual) := by
  induction cs generalizing rev with
  | nil => simp [loop]
  | cons e cs ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp sound
    obtain ⟨_,ok⟩ := first
    rw [List.filterMap_cons,List.filterMap_cons]
    rw [Located.entry,actual]
    cases kind : e.chunk.value with
    | content h raw payload =>
      simp [loop,item ok kind,ih later]
    | _ => exact ih later rev

variable {p : Profile} {fr : Frame} {a : Array UInt8}

theorem rows_exact (wire : fr.WireWord a.toList) :
    rows (expected fr.entries) = some (fr.entries.filterMap actual) := by
  have sound : ∀ e ∈ fr.entries, ∃ bs, e.chunk.Word bs := by
    intro e mem
    obtain ⟨_,_,_,word,_⟩ := wire.spans mem
    exact ⟨_,word⟩
  exact collect sound []

theorem listed_eq (ok : Structure p fr a.toList) :
    listed fr.entries = none ∨ listed fr.entries = some (expected fr.entries) := by
  obtain ⟨_,_,order⟩ := ok
  generalize (fr.entries.filterMap event).countP Event.starts = k at order
  generalize p.convention.footer fr.flags = active at order
  cases order with
  | compact only => exact Or.inl (empty only)
  | extended _ dir _ _ _ =>
    cases dir with
    | none eq _ => simp [listed,eq]
    | one eq => simp [listed,eq]

theorem listing_exact (physical : p.paddingAfterFooter = false)
    (ok : Structure p fr a.toList) (promised : Bool) :
    listing p.convention promised a =
      some ((listed fr.entries).map (fun _ => fr.entries.filterMap actual)) := by
  rw [listing,index_exact physical ok]
  rcases listed_eq ok with absent|present
  · rw [absent];rfl
  · simp [present,rows_exact ok.1]

end RCompress.Container.Access

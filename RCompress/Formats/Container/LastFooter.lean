import RCompress.Formats.Container.Layout
import RCompress.Algorithms.FooterPromise

namespace RCompress.Container.Access

theorem stop {cs : List Chunk} {e : Located} {i : Nat}
    (last : (locate i cs).getLast? = some e) :
    e.offset+e.chunk.size = endOffset i cs := by
  induction cs generalizing i with
  | nil => contradiction
  | cons x cs ih =>
    cases cs with
    | nil => simp [locate] at last;subst e;simp [endOffset]
    | cons y ys =>
      rw [locate,locate,List.getLast?_cons_cons] at last
      have endEq := ih (i := i+x.size) last
      simp only [endOffset,List.map_cons,List.sum_cons] at *
      omega

theorem inject {cs : List Located} {a b : Located} (unique : (cs.map Located.offset).Nodup)
    (left : a ∈ cs) (right : b ∈ cs) (eq : a.offset = b.offset) : a = b := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp left with rfl|inLeft
    · rcases List.mem_cons.mp right with rfl|inRight
      · rfl
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,inRight,eq.symm⟩))
    · rcases List.mem_cons.mp right with rfl|inRight
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,inLeft,eq⟩))
      · exact ih unique.2 inLeft inRight

variable {p : Profile} {fr : Frame} {xs : Bytes} {ptr : Nat}

theorem last_word {e : Located} (wire : fr.WireWord xs)
    (last : fr.entries.getLast? = some e) :
    ∃ pre bs, Chunk.Word e.chunk bs ∧ xs = pre++bs ∧ e.offset = pre.length := by
  obtain ⟨pre,bs,tail,ok,eq,off⟩ := wire.spans (List.mem_of_getLast? last)
  rw [Frame.entries,offsets_eq] at last
  have endEq : e.offset+e.chunk.size = fr.size := stop last
  rw [wire.size_eq,eq,List.length_append,List.length_append] at endEq
  have no : tail = [] := List.eq_nil_iff_length_eq_zero.mpr (by have := ok.length;omega)
  exact ⟨pre,bs,ok,by simpa [no] using eq,off⟩

theorem found (wire : fr.WireWord xs) (physical : p.paddingAfterFooter = false)
    (last : Last p fr.entries ptr) {f : Footer} (point : (ptr,f) ∈ fr.entries.filterMap Located.footer) :
    ∃ n, Footer.Suffix f n xs ∧ ptr+n = xs.length := by
  obtain ⟨entry,mem,hit⟩ := List.mem_filterMap.mp point
  rw [Located.footer] at hit
  split at hit
  next foot kind =>
    cases hit
    rw [Last,ending,physical,ite_eq_right (by decide)] at last
    obtain ⟨other,final,eq⟩ := Option.map_eq_some_iff.mp last
    have same := inject (unique_offset wire) (List.mem_of_getLast? final) mem eq
    subst other
    obtain ⟨pre,bs,ok,size,off⟩ := last_word wire final
    exact ⟨bs.length,⟨_,_,_,size,ok,kind,rfl⟩,by rw [size,List.length_append,off]⟩
  next => contradiction

end RCompress.Container.Access

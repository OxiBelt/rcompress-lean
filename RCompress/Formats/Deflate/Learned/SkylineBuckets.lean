import RCompress.Formats.Deflate.Learned.SkylineOrder

namespace RCompress.Deflate.Learned.Skyline.Bank
open RCompress.Deflate.Dynamic

abbrev State := Array (Option Nat)
def empty (w : Nat) : State := Array.replicate (slots w) none

def merge (b : Books) (w d : Nat) : Option Nat → Nat
  | none => d
  | some old => if Beats b w old d then old else d

def write (b : Books) (w : Nat) (q : State) (d : Nat) :=
  let i := key b w d
  if Live b d then q.setIfInBounds i (some (merge b w d (q[i]?.getD none))) else q

def build (b : Books) (w : Nat) (ds : List Nat) := ds.foldl (write b w) (empty w)

structure Valid (b : Books) (w : Nat) (ds : List Nat) (q : State) : Prop where
  size : q.size = slots w
  member : ∀ i e, q[i]? = some (some e) → e ∈ ds ∧ Live b e ∧ key b w e = i
  cover : ∀ d ∈ ds, Live b d → ∃ e, q[key b w d]? = some (some e) ∧ Beats b w e d

variable {b : Books} {w d e : Nat} {q : State} {ds : List Nat}

theorem initial (b : Books) (w : Nat) : Valid b w [] (empty w) := by
  refine ⟨Array.size_replicate,?_,by simp⟩
  intro i e hit
  rw [empty,Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem next (ok : Valid b w ds q) (d : Nat) : Valid b w (d::ds) (write b w q d) := by
  rw [write]
  by_cases yes : Live b d
  case neg =>
    rw [ite_eq_right yes]
    refine ⟨ok.size,?_,?_⟩
    · intro i e h
      have ⟨mem,correct⟩ := ok.member _ _ h
      exact ⟨List.mem_cons_of_mem _ mem,correct⟩
    · intro e hit live
      rcases List.mem_cons.mp hit with rfl|seen
      · contradiction
      · exact ok.cover _ seen live
  rw [ite_eq_left yes]
  let i := key b w d
  have lt : i < q.size := by rw [ok.size];exact inside _ yes
  let v := merge b w d (q[i]?.getD none)
  have update : (q.setIfInBounds i (some v))[i]? = some (some v) := by
    rw [Array.getElem?_setIfInBounds_self,ite_eq_left lt]
  have saved : (v ∈ d::ds ∧ Live b v ∧ key b w v = i) ∧ Beats b w v d ∧
      ∀ e, q[i]? = some (some e) → Beats b w v e := by
    have lookup := Array.getElem?_eq_getElem lt
    generalize q[i] = x at lookup
    cases x with
    | none =>
      have eq : v = d := by simp [v,lookup,merge]
      rw [eq]
      exact ⟨⟨List.mem_cons_self,yes,rfl⟩,(order b w).refl _,fun _ h => by rw [lookup] at h;cases h⟩
    | some e =>
      obtain ⟨mem,live,same⟩ := ok.member _ _ lookup
      by_cases win : Beats b w e d
      · have eq : v = e := by simp [v,lookup,merge,win]
        rw [eq]
        refine ⟨⟨List.mem_cons_of_mem _ mem,live,same⟩,win,?_⟩
        intro z seen
        rw [lookup] at seen
        cases seen;exact (order b w).refl _
      · have eq : v = d := by simp [v,lookup,merge,win]
        rw [eq]
        refine ⟨⟨List.mem_cons_self,yes,rfl⟩,(order b w).refl _,?_⟩
        intro z seen
        rw [lookup] at seen
        cases seen;exact (same_key live yes same).resolve_left win
  refine ⟨by rw [Array.size_setIfInBounds,ok.size],?_,?_⟩
  · intro j x seen
    by_cases same : i = j
    · subst j
      rw [update] at seen
      cases seen
      exact saved.1
    rw [Array.getElem?_setIfInBounds_ne same] at seen
    have ⟨mem,rest⟩ := ok.member _ _ seen
    exact ⟨List.mem_cons_of_mem _ mem,rest⟩
  · intro x hit live
    rcases List.mem_cons.mp hit with rfl|mem
    · exact ⟨_,update,saved.2.1⟩
    obtain ⟨e,h,better⟩ := ok.cover _ mem live
    by_cases same : i = key b w x
    · rw [← same] at h ⊢
      exact ⟨_,update,(order b w).trans (saved.2.2 e h) better⟩
    · exact ⟨_,(Array.getElem?_setIfInBounds_ne same).trans h,better⟩

theorem result (b : Books) (w : Nat) (ds : List Nat) :
    Valid b w ds (build b w ds) := by
  have aux {q : State} {seen : List Nat} (prior : Valid b w seen q) :
      Valid b w (ds.reverse++seen) (ds.foldl (write b w) q) := by
    induction ds generalizing seen q with
    | nil => exact prior
    | cons x xs ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
      exact ih (next prior x)
  have ok := aux (initial b w)
  rw [List.append_nil] at ok
  exact ⟨ok.size,fun _ _ h => ⟨List.mem_reverse.mp (ok.member _ _ h).1,(ok.member _ _ h).2⟩,
    fun _ h => ok.cover _ (List.mem_reverse.mpr h)⟩

end RCompress.Deflate.Learned.Skyline.Bank

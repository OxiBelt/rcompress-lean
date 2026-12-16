import RCompress.Formats.Zstd.Reverse.AnchorEvidence

namespace RCompress.Zstd.Backward.Anchor
open LZ RCompress.Zstd.Seq

def labels (b : Repeats) (qs : List Request) := (weighted (DP.start b) qs).labels

def freeEnd (b : Repeats) (qs : List Request) : Assignment :=
  match (labels b qs).minOn? DP.Label.cost with
  | some x => (x.rev.reverse,x.state)
  | none => ([],b)

def choose (b : Repeats) (ts : List Token) : Assignment :=
  match probe b ts with
  | some z => z
  | none => freeEnd b (asks 0 ts)

variable {r t : Repeats} {qs : List Request} {vs : List Nat} {ts : List Token} {v : Bytes}

theorem bound (b : Repeats) (qs : List Request) : (labels b qs).length ≤ 5 :=
  (weighted_bound _ _ (DP.start_coherent b)).1

theorem fallback (path : Realizes r qs vs t) :
    let z := freeEnd r qs
    Realizes r qs z.1 z.2 ∧ offsetPrice z.1 ≤ offsetPrice vs := by
  by_cases nil : qs = []
  · subst qs
    cases path
    exact ⟨.nil _,Nat.le_refl _⟩
  have init : (⟨r,0,[]⟩ : DP.Label) ∈ (DP.start r).labels := List.mem_cons_self ..
  obtain ⟨y,hit,_,cost⟩ := weighted_cover path (DP.start_coherent r) init rfl
  have valid : ∀ x ∈ (DP.start r).labels, DP.Valid firstPrice r [] x := by
    intro x seen
    simp [DP.start] at seen
    subst x
    exact ⟨.nil _,rfl⟩
  have existsLabel : labels r qs ≠ [] := List.ne_nil_of_mem hit
  have got := List.minOn?_eq_some_minOn (f := DP.Label.cost) existsLabel
  have lower := List.apply_minOn_le_of_mem (f := DP.Label.cost) hit
  obtain ⟨good,price⟩ := weighted_valid valid nil (List.minOn?_mem got)
  rw [freeEnd,got]
  refine ⟨good,?_⟩
  simp only [← price]
  exact Nat.le_trans lower (by simpa using cost)

theorem plan (legal : Expands Group.limits [] ts v) (small : v.length ≤ 131072)
    (path : Realizes r (asks 0 ts) vs t) :
    let z := choose r ts
    Realizes r (asks 0 ts) z.1 z.2 ∧
      (Search.serialize ts z.1).length ≤ (Search.serialize ts vs).length := by
  unfold choose
  split
  next z hit =>
    exact ⟨(correct legal small hit).1,minimum_bytes legal small hit _ _ path⟩
  next =>
    have ⟨ready,low⟩ := fallback path
    refine ⟨ready,?_⟩
    rw [← Floor.measured legal ready small,← Floor.measured legal path small]
    have len := (Search.Compare.spell legal r 0).length.symm.trans (List.length_map ..)
    exact Nat.add_le_add_left (affordable (ready.length.trans len) (path.length.trans len) low) _

theorem sound (r : Repeats) (legal : Expands Group.limits [] ts v)
    (small : v.length ≤ 131072) :
    Realizes r (asks 0 ts) (choose r ts).1 (choose r ts).2 :=
  (plan legal small (Search.Compare.spell legal r 0)).1

end RCompress.Zstd.Backward.Anchor

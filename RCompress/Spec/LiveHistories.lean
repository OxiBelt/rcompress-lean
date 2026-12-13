import RCompress.Algorithms.SlotProfile
import RCompress.Spec.RecentReach

namespace RCompress.Brotli.Encode.Cache

structure Live where
  base : Recent
  allowed : Shape
  deriving Repr

instance : Inhabited Live := ⟨⟨{},empty⟩⟩

def Live.contains (v : Live) (r : Recent) := ∃ i, v.allowed.enabled i ∧ r = view v.base i

def Live.next (v : Live) : Phrase → Live
  | .tail _ => v
  | .back _ d _ => ⟨move v.base d,v.allowed.tick (decide (d = v.base.last))⟩

def Live.scan (v : Live) (ps : List Phrase) := ps.foldl Live.next v
def initial (r : Recent) : Live := ⟨r,empty⟩

variable {r t : Recent} {v : Live} {ps : List Phrase} {w : Nat}

theorem initial_only : (initial r).contains t ↔ t = r := by
  constructor
  · rintro ⟨i,live,rfl⟩
    have unique : ∀ j : Fin 8, empty.enabled j → j = 7 := by decide +kernel
    rw [unique i live];rfl
  · rintro rfl
    exact ⟨7,rfl,rfl⟩

theorem code (r : Recent) (d : Nat) (i : Slot) :
    stepIndex (decide (d = r.last)) i = push r d i := by
  apply Fin.ext
  simp [stepIndex,push]

theorem next_iff (q : Phrase) :
    (v.next q).contains t ↔ ∃ u, v.contains u ∧ t ∈ destinations u q := by
  cases q with
  | tail xs =>
    constructor
    · exact fun h => ⟨t,h,List.mem_cons_self ..⟩
    · rintro ⟨u,h,mem⟩;rw [List.mem_singleton.mp mem];exact h
  | back xs d n =>
    constructor
    · rintro ⟨j,live,rfl⟩
      change (v.allowed.tick (decide (d = v.base.last))).enabled j = true at live
      rcases (transition ..).mp live with ⟨eq,enabled⟩|⟨i,enabled,rfl⟩
      · have same := of_decide_eq_true eq
        refine ⟨_,⟨j,enabled,rfl⟩,?_⟩
        rw [destinations,first,ite_eq_left same,Live.next,move,ite_eq_left same]
        exact List.mem_cons_self ..
      · refine ⟨_,⟨i,enabled,rfl⟩,?_⟩
        rw [Live.next,code]
        change view (move v.base d) (push v.base d i) ∈ _
        rw [← shifted,destinations]
        split <;> simp
    · rintro ⟨u,⟨i,enabled,rfl⟩,member⟩
      have advance : (v.next (.back xs d n)).contains
          ⟨d,(view v.base i).last,(view v.base i).second,(view v.base i).third⟩ := by
        refine ⟨stepIndex (decide (d = v.base.last)) i,
          (transition ..).mpr (.inr ⟨i,enabled,rfl⟩),?_⟩
        rw [code];exact shifted ..
      rw [destinations] at member
      split at member
      next same =>
        rw [first] at same
        rcases List.mem_cons.mp member with rfl|m
        · refine ⟨i,(transition ..).mpr (.inl ⟨decide_eq_true same,enabled⟩),?_⟩
          simp [Live.next,move,same]
        · rw [List.mem_singleton.mp m];exact advance
      next => rw [List.mem_singleton.mp member];exact advance

theorem scan_iff : (v.scan ps).contains t ↔ ∃ r, v.contains r ∧ t ∈ endings r ps := by
  induction ps generalizing v with
  | nil =>
    constructor
    · exact fun h => ⟨t,h,List.mem_cons_self ..⟩
    · rintro ⟨r,h,seen⟩;rw [List.mem_singleton.mp seen];exact h
  | cons q ps ih =>
    change ((v.next q).scan ps).contains t ↔ _
    rw [ih]
    constructor
    · rintro ⟨z,front,tail⟩
      obtain ⟨u,first,mid⟩ := (next_iff q).mp front
      exact ⟨_,first,List.mem_flatMap.mpr ⟨z,mid,tail⟩⟩
    · rintro ⟨u,first,hit⟩
      obtain ⟨z,mid,tail⟩ := List.mem_flatMap.mp hit
      exact ⟨_,(next_iff q).mpr ⟨_,first,mid⟩,tail⟩

theorem exact (width : legal w) (fit : ∀ q ∈ ps, Feasible w q) (mode : Config) :
    ((initial r).scan ps).contains t ↔ ∃ qs, Schedule mode.params r ps qs t := by
  rw [scan_iff]
  simpa only [initial_only,exists_eq_left] using (reachable (r := r) (t := t) (mode := mode) width fit)

end RCompress.Brotli.Encode.Cache

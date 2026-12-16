import RCompress.Formats.Deflate.Learned.LearnedEnabled

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint

def sizes (b : Model) (cap : Nat) :=
  (List.range' 1 258).filter (active b cap)

variable {b : Model} {n cap i : Nat} {t : Token} {r : Request}

theorem range (ok : Possible b cap n) : 1 ≤ n ∧ n ≤ 258 := by
  obtain ⟨t,legal,_,rfl⟩ := ok
  cases t with
  | lit => exact ⟨Nat.le_refl _,show 1 ≤ 258 by decide⟩
  | copy d n =>
    change 1 ≤ n ∧ n ≤ 258
    exact ⟨Nat.le_trans (by decide) legal.1,legal.2.1⟩

theorem mem : n ∈ sizes b cap ↔ Possible b cap n := by
  rw [sizes,List.mem_filter,exact,List.mem_range']
  refine and_iff_right_of_imp ?_
  intro ok
  have := range ok
  exact ⟨n-1,by omega,by omega⟩

def radius (b : Model) (cap : Nat) :=
  Ring.peak id (sizes b cap)

theorem least (m : Nat) :
    radius b cap ≤ m ↔ ∀ n, Possible b cap n → n ≤ m := by
  simp only [radius,Ring.peak_iff,mem,id]

theorem limit (b : Model) (cap : Nat) : radius b cap ≤ 258 :=
  (least 258).mpr (fun _ ok => (range ok).2)

theorem possible (b : Model) (hit : t ∈ r.work.restricted.edges i) (ok : b.enabled t) :
    Possible b r.work.cap t.size :=
  ⟨t,(Model.permission (Quote.edge hit)).mp ok,
    (HistoryGraph.allowed.mp (Graph.edges_iff.mp hit)).2,rfl⟩

theorem bound (b : Model) (hit : t ∈ r.work.restricted.edges i) (ok : b.enabled t) :
    t.size ≤ radius b r.work.cap :=
  (least _).mp (Nat.le_refl _) t.size (possible b hit ok)

theorem maximum (b : Model) (cap : Nat) (nonzero : 0 < radius b cap) :
    Possible b cap (radius b cap) := by
  have hit : ∃ n, Possible b cap n ∧ radius b cap-1 < n := by
    apply Classical.byContradiction
    intro bad
    have less : radius b cap ≤ radius b cap-1 :=
      (least _).mpr fun n ok => Nat.le_of_not_gt fun bigger => bad ⟨n,ok,bigger⟩
    omega
  obtain ⟨n,ok,le⟩ := hit
  have hi : n ≤ radius b cap := (least _).mp (Nat.le_refl _) n ok
  rwa [show radius b cap = n by omega]

end RCompress.Deflate.Learned.Reach

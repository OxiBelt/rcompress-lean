import RCompress.Formats.Zstd.WindowJump

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

structure Task where
  request : Request
  allow : Forms

def Task.options (t : Task) := menu t.request t.allow

def Task.shared (t : Task) := t.allow .unknown || !t.allow .segment

def synchronize (ts : List Task) :=
  if ts.all Task.shared then pair fee rounded (ts.map Task.options)
  else points fee (ts.map Task.options)

variable {ts : List Task} {c : Bill}

theorem common (ok : ts.all Task.shared = true) :
    Synchronized fee rounded (ts.map Task.options) := by
  refine ⟨Grid.enough,?_⟩
  intro row mem a left b right w low high gain
  obtain ⟨t,hit,rfl⟩ := List.mem_map.mp mem
  have choice := List.all_eq_true.mp ok t hit
  simp only [Task.shared,Bool.or_eq_true,Bool.not_eq_true'] at choice
  exact jump choice left right w low high gain

theorem exact :
    c ∈ synchronize ts ↔ Efficient fee (ts.map Task.options) c := by
  rw [synchronize]
  split
  next yes => exact pair_iff (common yes)
  next => exact points_iff

theorem two (ok : ts.all Task.shared = true) : (synchronize ts).length ≤ 2 := by
  rw [synchronize,ite_eq_left ok]
  exact pair_bound ..

theorem bound (ts : List Task) : (synchronize ts).length ≤ 1+2*ts.length := by
  have shape : ((ts.map Task.options).map List.length).sum ≤ 2*ts.length := by
    induction ts with
    | nil => exact Nat.zero_le _
    | cons t ts ih =>
      have small : t.options.length ≤ 2 := Retarget.two ..
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons]
      omega
  by_cases ok : ts.all Task.shared = true
  · by_cases emp : ts = []
    · subst ts; decide +kernel
    · have := List.length_pos_iff.mpr emp
      have := two ok
      omega
  · rw [synchronize,ite_eq_right ok]
    exact Nat.le_trans (point_count ..) (Nat.add_le_add_left shape _)

end RCompress.Zstd.Retarget.Archive

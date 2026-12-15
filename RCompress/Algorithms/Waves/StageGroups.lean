import RCompress.Algorithms.Waves.StageWitness

namespace RCompress.LZ.Wave.Uniform
open Profile

def used (n : Nat) := if n = 0 then 0 else 1

def pattern (r q b m : Nat) :=
  List.replicate q r ++ List.replicate (used b) b ++ List.replicate (m-q-used b) 0

theorem zeroDepth (r m : Nat) : fill r 0 m = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fill,Nat.min_zero,Nat.zero_sub,ih,List.replicate_succ]

theorem shape {r b : Nat} (small : b < r) {q m : Nat} (cap : q*r+b ≤ m*r) :
    fill r (q*r+b) m = pattern r q b m := by
  induction q generalizing m with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add] at cap ⊢
    by_cases h : b = 0
    · rw [h,zeroDepth];simp [pattern,used]
    · cases m with
      | zero => rw [Nat.zero_mul] at cap;omega
      | succ m =>
        rw [fill,Nat.min_eq_right (Nat.le_of_lt small),Nat.sub_eq_zero_of_le (by omega),
          zeroDepth,pattern,used,ite_eq_right h]
        rfl
  | succ q ih =>
    cases m with
    | zero =>
      rw [Nat.zero_mul,Nat.succ_mul] at cap
      omega
    | succ m =>
      rw [Nat.succ_mul,Nat.succ_mul] at cap
      rw [Nat.succ_mul,fill,Nat.min_eq_left (by omega),
        show q*r+r+b-r = q*r+b by omega,ih (m := m) (by omega)]
      simp only [pattern,List.replicate_succ,List.cons_append,Nat.succ_sub_succ_eq_sub]

theorem packed {r s m : Nat} (pos : 0 < r) (cap : s ≤ m*r) :
    fill r s m = pattern r (s/r) (s%r) m := by
  have eq : s/r*r+s%r = s := by rw [Nat.mul_comm,Nat.div_add_mod]
  have h := shape (Nat.mod_lt s pos) (q := s/r) (m := m) (by omega)
  rwa [eq] at h

structure Group where
  task : Task
  count : Nat
  deriving Repr, DecidableEq

def groups (r n s : Nat) : List Group :=
  if s < Profile.budget r n then
    let q := s/r
    let b := s%r
    let m := lower r n s
    [⟨whole r r,q⟩,⟨whole r b,used b⟩,⟨whole r 0,m-q-used b⟩]
  else
    let w := 2^r
    let t := n%w
    [⟨whole r r,n/w⟩,⟨⟨⟨w,roundsFor t 1⟩,t⟩,used t⟩]

def openGroups (gs : List Group) := gs.flatMap fun g => List.replicate g.count g.task

theorem compact (r n s : Nat) :
    (groups r n s).length ≤ 3 ∧ openGroups (groups r n s) = build r n s := by
  rw [groups,build]
  split
  next low =>
    rw [packed (nonzero low) (feasible (Nat.le_of_lt low)),pattern]
    simp only [openGroups,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      List.map_replicate,List.append_assoc,List.length_cons,List.length_nil]
    exact ⟨Nat.le_refl _,trivial⟩
  next =>
    refine ⟨by simp,?_⟩
    simp only [openGroups,List.flatMap_cons,List.flatMap_nil,List.append_nil,blocks,whole,
      finalIssue,used]
    split <;> rfl

end RCompress.LZ.Wave.Uniform

namespace RCompress.LZ.Wave.Uniform

def changes : List Task → Nat
  | [] | [_] => 0
  | a::b::xs => (if a.mode = b.mode then 0 else 1)+changes (b::xs)

theorem same (n : Nat) (t : Task) (xs : List Task) :
    changes (List.replicate n t ++ xs) ≤ (if xs.isEmpty then 0 else 1)+changes xs := by
  induction n with
  | zero => exact Nat.le_add_left ..
  | succ n ih =>
    cases n with
    | zero =>
      cases xs with
      | nil => exact Nat.le_refl _
      | cons a xs =>
        change changes (t::a::xs) ≤ 1+changes (a::xs)
        rw [changes];split <;> omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append,List.replicate_succ,List.cons_append,changes,
        ite_eq_left rfl,Nat.zero_add]
      rw [List.replicate_succ,List.cons_append] at ih
      exact ih

theorem boundary (gs : List Group) : changes (openGroups gs) ≤ gs.length-1 := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    change changes (List.replicate g.count g.task ++ openGroups gs) ≤ _
    refine Nat.le_trans (same ..) ?_
    cases gs with
    | nil => exact Nat.le_refl _
    | cons h gs =>
      simp only [List.length_cons] at ih ⊢
      split <;> omega

theorem turns (r n s : Nat) : changes (build r n s) ≤ 2 := by
  have ⟨limit,eq⟩ := compact r n s
  have count := boundary (groups r n s)
  rw [eq] at count;omega

def amount (gs : List Group) := (gs.map (fun g => g.count*g.task.lanes)).sum

def costGroups (gs : List Group) : Profile.Price :=
  ((gs.map Group.count).sum,(gs.map fun g => g.count*g.task.mode.stages).sum)

theorem summary (gs : List Group) :
    amount gs = ((openGroups gs).map Task.lanes).sum ∧
      costGroups gs = Profile.total.score (openGroups gs) := by
  rw [Profile.score]
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    simp only [amount,costGroups,Prod.mk.injEq] at ih ⊢
    change _ = (List.map _ (List.replicate g.count g.task ++ openGroups gs)).sum ∧
      _ = (List.replicate g.count g.task ++ openGroups gs).length ∧
      _ = (List.map _ (List.replicate g.count g.task ++ openGroups gs)).sum
    simp only [List.length_append,List.length_replicate,List.map_cons,List.map_append,
      List.map_replicate,List.sum_cons,List.sum_append,List.sum_replicate_nat]
    exact ⟨congrArg (_+·) ih.1,congrArg (_+·) ih.2.1,congrArg (_+·) ih.2.2⟩

theorem correct {r n s : Nat} (fit : s ≤ Profile.budget r n) :
    amount (groups r n s) = n ∧ costGroups (groups r n s) = (lower r n s,s) := by
  have ⟨amount,score⟩ := summary (groups r n s)
  rw [(compact ..).2] at amount score
  obtain ⟨valid,eq⟩ := constructed fit
  rw [amount,valid.count.1,Profile.run,List.length_replicate,score,eq]
  exact ⟨rfl,rfl⟩

end RCompress.LZ.Wave.Uniform

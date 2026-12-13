import RCompress.Formats.Zstd.ScheduleFrame

namespace RCompress.Zstd.Schedule
open Retention

variable {lib : Library} {src : Group.Source} {xs : Bytes} {n b : Nat}

/-- Replacing nothing is always available. -/
theorem stay (r : Choice) (rs : List Choice) (s : Tree) :
    (solve (r::rs) s).cost ≤ (r.hold s).fee + (solve rs s).cost := by
  rw [equation]
  exact (chosen _ _).2.1

theorem free (lib : Library) (src : Group.Source) (xs : Bytes) (last : Bool) (t : Tracks) :
    ((row lib src last xs).hold none).fee =
      (Group.pick (Group.engine src false) t xs last).1.bytes.length := by
  rw [Group.pick_size]
  have take (blk : Block) (p z : Bytes) :
      (retain last blk p z none).fee = 3 + min blk.payload.length
        ((Literals.store p).length + z.length) := by
    rw [retain]
    split
    next h =>
      change (Literals.store p).length + z.length < _ at h
      rw [Nat.min_eq_right (Nat.le_of_lt h)];rfl
    next h =>
      change ¬(Literals.store p).length + z.length < _ at h
      rw [Nat.min_eq_left (Nat.le_of_not_gt h)]
  simp only [row,take,Group.engine,Group.propose,
    Group.optimize,Bool.false_eq_true,↓reduceIte,List.length_append]

theorem noWorse (lib : Library) (src : Group.Source) (b : Nat) (xs : Bytes) (n : Nat) (t : Tracks) :
    (solve (chunks lib src b xs n) none).cost ≤
      (Group.body (Group.plan (Group.engine src false) b t xs n)).length := by
  induction n generalizing xs t with
  | zero =>
    rw [chunks,Group.plan]
    apply Nat.le_trans (stay ..)
    rw [free _ _ _ _ t]
    simp [Group.body,solve,build,ask]
  | succ n ih =>
    simp [chunks,Group.plan]
    apply Nat.le_trans (stay ..)
    rw [free _ _ _ _ t]
    simp only [Group.body,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (Nat.le_refl _) (ih _ _)

theorem compare (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (frame lib src n xs).length ≤ (Group.frame (Group.engine src false) n xs).length := by
  rw [exactSize,Group.frame,Group.blocks_eq,List.length_append,
    show plainHeader.bytes.length = 6 by decide +kernel]
  exact Nat.add_le_add_left (noWorse ..) _

theorem dimensions {m : Nat} (limit : ∀ ys, (lib ys).length ≤ m) (src : Group.Source)
    (b : Nat) (xs : Bytes) (n : Nat) :
    (chunks lib src b xs n).length = n+1 ∧ ∀ r ∈ chunks lib src b xs n, r.menu.length ≤ m := by
  induction n generalizing xs with
  | zero =>
    rw [chunks]
    exact ⟨rfl,by simpa using Nat.le_trans (menuBound lib src true xs) (limit _)⟩
  | succ n ih =>
    rw [chunks,List.length_cons,List.forall_mem_cons]
    exact ⟨congrArg Nat.succ (ih _).1,Nat.le_trans (menuBound ..) (limit _),(ih _).2⟩

theorem pair_work (src : Group.Source) (n : Nat) (xs : Bytes) :
    let blocks := Group.turns xs (Group.width n) + 1
    work (prepare pair src n xs) ≤ blocks * blocks := by
  have dims := dimensions pair_size src (Group.width n) xs (Group.turns xs (Group.width n))
  have bound := quadratic _ dims.2
  rw [dims.1,Nat.add_sub_cancel] at bound
  dsimp only [prepare]
  generalize Group.turns xs (Group.width n) = k at bound ⊢
  rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_assoc] at bound
  exact Nat.le_trans bound (by omega)

end RCompress.Zstd.Schedule

import RCompress.Algorithms.Waves.CompactRings
import RCompress.Algorithms.Waves.WaveProfiles

namespace RCompress.LZ.Wave.Local

/-- Longest legal ending width, zero at the empty prefix. -/
def reach (xs : List Op) (m : Mode) (e : Nat) := e-earliest xs m e

def Covered (w depth : Nat) (m : Mode) :=
  m.width ≤ w ∧ (m.stages ≤ depth ∨ m.width ≤ 2^m.stages)

def limit (top : Nat) (fresh : Array Nat) (m : Mode) :=
  fresh[m.stages]?.getD top

def bump (m : Mode) (prior fresh : Nat) := min m.width (min (prior+1) fresh)

theorem increment (xs : List Op) (e : Nat) {m : Mode} {w : Nat} (enough : m.width ≤ w) :
    reach xs m (e+1) = bump m (reach xs m e) (distance xs w m.stages (e+1)) := by
  have h := read xs w m.stages (e+1)
  have cap := capped xs m e
  have old := within xs (2^m.stages) (e+1)
  rw [reach,grow,bump,reach];omega

theorem fits (xs : List Op) (m : Mode) (e : Nat) :
    reach xs m e ≤ e ∧ reach xs m e ≤ m.width := by
  simp only [reach,earliest];omega

theorem exact {w d t : Nat} {xs : List Op} {m : Mode} {h out : Bytes}
    (run : execute h xs = some out) (endAt : t+1 ≤ xs.length) (eligible : Covered w d m) :
    let fresh := (Bank.values xs w (t+1) 0 d).toArray
    bump m (reach xs m t) (limit w fresh m) = reach xs m (t+1) := by
  rw [increment xs t eligible.1]
  dsimp only [limit]
  rw [List.getElem?_toArray]
  by_cases small : m.stages ≤ d
  · rw [Bank.get _ _ _ _ small,Nat.zero_add];rfl
  · rw [List.getElem?_eq_none (by rw [Bank.size];omega),Option.getD_none]
    have lo := (range run endAt w m.stages).1
    unfold Covered at eligible
    unfold bump;omega

def windows (menu : List Mode) (xs : List Op) (e : Nat) :=
  menu.map fun m => (m,reach xs m e)

def widen (w : Nat) (fresh : Array Nat) (old : List (Mode × Nat)) :=
  old.map fun (m,prior) => (m,bump m prior (limit w fresh m))

theorem columns {w d t : Nat} {xs : List Op} {menu : List Mode} {h out : Bytes}
    (run : execute h xs = some out) (endAt : t+1 ≤ xs.length)
    (ok : ∀ m ∈ menu, Covered w d m) :
    widen w (Bank.values xs w (t+1) 0 d).toArray (windows menu xs t) =
      windows menu xs (t+1) := by
  rw [widen,windows,List.map_map,windows]
  apply List.map_congr_left
  intro m mem
  exact congrArg (Prod.mk m) (exact run endAt (ok m mem))

theorem dyadic (r : Nat) : ∀ m ∈ Profile.menu r, Covered (2^r) (r-1) m := by
  intro m mem
  obtain ⟨size,depth⟩ := Profile.options.mp mem
  refine ⟨Nat.le_of_eq size,?_⟩
  by_cases full : m.stages = r
  · right;rw [full,size];exact Nat.le_refl _
  · left;omega

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

/-- Largest depth whose fresh value can be tighter than the width.
    A single raw distance is harmless even when no lookup is needed. -/
def depth (w : Nat) := roundsFor w 1 - 1

theorem universal (w d : Nat) :
    (∀ m, m.width ≤ w → Covered w d m) ↔ depth w ≤ d := by
  have eq : w ≤ 2^(d+1) ↔ depth w ≤ d := by
    unfold depth
    have h := stages (d := 1) (by decide) w (d+1)
    rw [Nat.mul_one] at h
    omega
  constructor
  · intro all
    have either : d+1 ≤ d ∨ w ≤ 2^(d+1) :=
      (all ⟨w,d+1⟩ (Nat.le_refl _)).2
    exact eq.mp (either.resolve_left (by omega))
  · intro fit m le
    refine ⟨le,?_⟩
    by_cases first : m.stages ≤ d
    · exact Or.inl first
    · exact Or.inr (Nat.le_trans le (Nat.le_trans (eq.mpr fit)
        (Nat.pow_le_pow_right (by decide) (by omega))))

def widest (menu : List Mode) := menu.foldl (fun x m => max x m.width) 0

theorem contains (menu : List Mode) :
    ∀ m ∈ menu, Covered (widest menu) (depth (widest menu)) m := by
  have bound (ms : List Mode) (x : Nat) :
      x ≤ ms.foldl (fun n m => max n m.width) x ∧
        ∀ m ∈ ms, m.width ≤ ms.foldl (fun n m => max n m.width) x := by
    induction ms generalizing x with
    | nil => simp
    | cons m ms ih =>
      obtain ⟨h,all⟩ := ih (max x m.width)
      rw [List.foldl_cons,List.forall_mem_cons]
      exact ⟨Nat.le_trans (Nat.le_max_left ..) h,Nat.le_trans (Nat.le_max_right ..) h,all⟩
  intro m mem
  exact (universal ..).mpr (Nat.le_refl _) m ((bound menu 0).2 _ mem)

theorem restore (xs : List Op) (m : Mode) (e : Nat) :
    e-reach xs m e = earliest xs m e := by
  rw [reach,Nat.sub_sub_self (capped ..)]

end RCompress.LZ.Wave.Local

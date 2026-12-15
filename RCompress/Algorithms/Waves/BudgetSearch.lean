import RCompress.Algorithms.Waves.RebaseOracle
import RCompress.Algorithms.Waves.ModeScan
import RCompress.Algorithms.PivotBisect

namespace RCompress.LZ.Wave.Rebase.Search

open RCompress.CRC.Pivot

/-- No list of positions is allocated. The exclusive endpoint is
    an artificial success, never passed to the predicate. -/
def first (test : Nat → Bool) (lo stop : Nat) :=
  bisect (fun i => decide (stop ≤ i) || test i) lo stop

variable {lo stop : Nat} {test : Nat → Bool}

theorem range {lo stop : Nat} (test : Nat → Bool) (le : lo ≤ stop) :
    lo ≤ (bisect test lo stop).1 ∧ (bisect test lo stop).1 ≤ stop := by
  rw [bisect]
  split
  next => simp only;omega
  next =>
    dsimp only
    split
    · have := range test (by omega : lo ≤ (lo+stop)/2);omega
    · have := range test (by omega : (lo+stop)/2+1 ≤ stop);omega
termination_by stop-lo
decreasing_by all_goals omega

theorem bounds (test : Nat → Bool) (le : lo ≤ stop) :
    lo ≤ (first test lo stop).1 ∧ (first test lo stop).1 ≤ stop := range _ le

theorem exact (mono : ∀ i j, i ≤ j → test i → test j) (le : lo ≤ stop) {i : Nat}
    (lower : lo ≤ i) (upper : i < stop) :
    test i ↔ (first test lo stop).1 ≤ i := by
  let t := fun k => decide (stop ≤ k) || test k
  have increasing : ∀ a b, a ≤ b → t a → t b := by
    simp only [t,Bool.or_eq_true,decide_eq_true_eq]
    rintro a b h (ge|yes)
    · exact .inl (Nat.le_trans ge h)
    · exact .inr (mono a b h yes)
  obtain ⟨hit,low⟩ := least increasing le (by simp [t])
  have pred : t i ↔ test i := by simp [t,Nat.not_le_of_lt upper]
  rw [← pred]
  exact ⟨low i lower,fun h => increasing _ _ h hit⟩

theorem probes (test : Nat → Bool) {k : Nat} (le : lo ≤ stop) (fit : stop-lo < 2^k) :
    (first test lo stop).2 ≤ k := tests _ le fit

/-- Comparison trees may adaptively select a query index based
    on all prior answers. Their leaves are guesses for the cutoff. -/
inductive Tree where
  | give (answer : Nat)
  | probe (index : Nat) (yes no : Tree)

def Tree.run (threshold : Nat) : Tree → Nat
  | .give a => a
  | .probe i yes no => if threshold ≤ i then yes.run threshold else no.run threshold

def Tree.height : Tree → Nat
  | .give _ => 0
  | .probe _ yes no => max yes.height no.height + 1

theorem lower (tree : Tree) (lo stop : Nat)
    (correct : ∀ x, lo ≤ x → x ≤ stop → tree.run x = x) :
    stop+1-lo ≤ 2^tree.height := by
  induction tree generalizing lo stop with
  | give a =>
    simp only [Tree.run] at correct
    rw [Tree.height,Nat.pow_zero]
    by_cases le : lo ≤ stop
    · have := correct lo (Nat.le_refl _) le
      have := correct stop le (Nat.le_refl _)
      omega
    · omega
  | probe i yes no pos neg =>
    have a := pos lo (min i stop) (by
      intro x l h
      have := correct x l (by omega)
      rwa [Tree.run,ite_eq_left (by omega : x ≤ i)] at this)
    have b := neg (max lo (i+1)) stop (by
      intro x l h
      have := correct x (by omega) h
      rwa [Tree.run,ite_eq_right (by omega : ¬x ≤ i)] at this)
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left yes.height no.height)
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right yes.height no.height)
    rw [Tree.height,Nat.pow_succ];omega

end RCompress.LZ.Wave.Rebase.Search

namespace RCompress.LZ.Wave.Rebase

def Within (ts : List Token) (menu : List Mode) (f : Fee) (budget cap : Nat) :=
  ∃ xs, Program cap ts xs ∧ ∃ tasks, Schedule menu xs tasks ∧ bill f tasks ≤ budget

def affordable (ts : List Token) (menu : List Mode) (f : Fee) (budget cap : Nat) : Bool :=
  decide (required ts ≤ cap) &&
    (Local.Skip.estimate menu f (Shortcut.program cap ts)).any (· ≤ budget)

variable {ts : List Token} {menu : List Mode} {f : Fee} {budget cap a b : Nat}
    {p : Limits} {h out : Bytes}

theorem Within.mono (valid : Expands p h ts out) (le : a ≤ b) (ok : Within ts menu f budget a) :
    Within ts menu f budget b := by
  obtain ⟨xs,mem,tasks,live,price⟩ := ok
  exact ⟨_,maximal valid (Nat.le_trans mem.required_le le),tasks,
    Shortcut.monotone le (mem.keeps live),price⟩

theorem affordable_iff (valid : Expands p h ts out) :
    affordable ts menu f budget cap ↔ Within ts menu f budget cap := by
  rw [affordable,Bool.and_eq_true,decide_eq_true_eq,
    Local.Skip.price_eq (Shortcut.accurate cap valid)]
  cases hit : DP.solve menu f (Shortcut.program cap ts) with
  | none =>
    constructor
    · intro h;cases h.2
    · rintro ⟨xs,ok,tasks,live,_⟩
      exact (DP.impossible.mp hit tasks (ok.keeps live)).elim
  | some path =>
    simp only [Option.map_some,Option.any_some,decide_eq_true_eq]
    obtain ⟨best,price⟩ := DP.solved hit
    rw [price]
    constructor
    · rintro ⟨enough,le⟩
      exact ⟨_,maximal valid enough,_,best.1,le⟩
    · rintro ⟨xs,ok,tasks,legal,le⟩
      exact ⟨ok.required_le,Nat.le_trans (best.2 _ (ok.keeps legal)) le⟩

theorem find (valid : Expands p h ts out) (budget : Nat) (enough : required ts ≤ b)
    (le : a ≤ b) :
    Within ts menu f budget a ↔
      (Search.first (affordable ts menu f budget) (required ts) (b+1)).1 ≤ a := by
  by_cases good : required ts ≤ a
  · rw [← affordable_iff valid]
    exact Search.exact (fun i j h e => (affordable_iff valid).mpr
      (Within.mono valid h ((affordable_iff valid).mp e))) (by omega) good (by omega)
  · have lower := (Search.bounds (affordable ts menu f budget)
      (by omega : required ts ≤ b+1)).1
    exact iff_of_false (fun ⟨_,ok,_⟩ => good ok.required_le) (by omega)

end RCompress.LZ.Wave.Rebase

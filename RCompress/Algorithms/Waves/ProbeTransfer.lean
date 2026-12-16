import RCompress.Algorithms.Waves.ProbeWorkloads

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat}

def miss (j : Key n) (xs : List (Input n)) := xs.filter (fun x => !(x j))

def next (m : Nat) (v : Nat × Nat) :=
  (if m = 0 then 0 else v.1+1,m+v.2)

theorem nil_profile (ks : List (Key n)) : profile [] ks = (0,0) := rfl

theorem empty (xs : List (Input n)) : profile xs [] = (0,0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (max (rank x []) (profile xs []).1,rank x [] + (profile xs []).2) = _
    rw [ih]
    rfl

theorem add (x : Input n) (xs : List (Input n)) (ks : List (Key n)) :
    profile (x::xs) ks = (max (rank x ks) (profile xs ks).1,
      rank x ks+(profile xs ks).2) := rfl

theorem recurrence (j : Key n) (ks : List (Key n)) (xs : List (Input n)) :
    profile xs (j::ks) = next xs.length (profile (miss j xs) ks) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [add,ih,first,List.length_cons]
    have emptyTail : xs.length = 0 → profile (miss j xs) ks = (0,0) := by
      intro z
      obtain rfl := List.length_eq_zero_iff.mp z
      rfl
    have step : miss j (x::xs) = if x j then miss j xs else x::miss j xs := by
      cases h : x j <;> simp [miss,h]
    rw [step]
    cases x j <;> simp only [Bool.false_eq_true,ite_false,ite_true,add,next]
    all_goals
      by_cases zero : xs.length = 0
      · rw [emptyTail zero];simp [zero] <;> omega
      · simp only [ite_eq_right zero,Nat.succ_ne_zero,ite_false]
        apply Prod.ext <;> dsimp only <;> omega

theorem monotone_next (m : Nat) {p q : Nat × Nat} (le : Under p q) :
    Under (next m p) (next m q) := by
  unfold next Under
  dsimp only
  obtain ⟨x,y⟩ := le
  split <;> omega

end RCompress.LZ.Wave.Joint.Probe.Normal

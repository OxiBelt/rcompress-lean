import RCompress.Cost.CorrectionBound

namespace RCompress.PrefixCode.Bid.Repair

def previous (b : Nat) (xs : List Nat) := vector b (Bid.price b xs-1) xs

def excess (b : Nat) (xs : List Nat) := PM.area b (previous b xs) - 2^b

def trial (b : Nat) (xs : List Nat) :=
  (corrected b (excess b xs) xs (previous b xs)).map (finish b)

def prefer (xs base : List Nat) (extra : Option (List Nat)) :=
  match extra with
  | none => base
  | some ys => if PM.pathCost xs ys < PM.pathCost xs base then ys else base

def both (b : Nat) (xs : List Nat) := prefer xs (build b xs) (trial b xs)

variable {b : Nat} {xs ls : List Nat}

theorem before (src : Source b xs) :
    Witness b (Bid.price b xs) xs (previous b xs) := by
  let p := Bid.price b xs
  have old {fs : List Nat} (yes : Positive fs) : Witness b p fs (vector b (p-1) fs) := by
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      obtain ⟨active,rest⟩ := List.forall_mem_cons.mp yes
      exact .step (stable src.depth active (by omega : p-1 ≤ p) (by omega)) (ih rest)
  exact old src.weights

theorem over (src : Source b xs) :
    PM.area b (previous b xs) = 2^b + excess b xs := by
  have full : 2^b ≤ need b (Bid.price b xs-1) xs := by
    by_cases z : Bid.price b xs = 0
    · rw [z,Nat.zero_sub,start src z];exact Nat.le_refl _
    · exact Nat.le_of_lt (too_much src (by omega))
  rw [excess,previous,used_eq,Nat.add_sub_of_le full]

theorem usable (src : Source b xs) (hit : trial b xs = some ls) :
    PM.Complete xs.length b ls := by
  obtain ⟨u,selected,rfl⟩ := Option.map_eq_some_iff.mp hit
  have shape := (before src).shape
  exact (complete src (attainable shape.1 shape.2 (over src) selected)).1

theorem full (src : Source b xs) : PM.Complete xs.length b (both b xs) := by
  rw [both]
  cases e : trial b xs with
  | none => exact Bid.complete src
  | some ls =>
    rw [prefer]
    split
    · exact usable src e
    · exact Bid.complete src

end RCompress.PrefixCode.Bid.Repair

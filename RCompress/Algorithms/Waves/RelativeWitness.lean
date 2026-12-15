import RCompress.Algorithms.Waves.RollingLimits

namespace RCompress.LZ.Wave.Local.Age

def row (w a : Nat) (cut : Bool) (t : Nat) : Op :=
  if t = w then .back (w-2*a)
  else if 2*a < t ∨ (cut ∧ t = 2) then .byte 65 else .back 1

def input (w a : Nat) (cut : Bool) :=
  (List.range w).map fun i => row w a cut (i+1)

theorem length (w a : Nat) (cut : Bool) : (input w a cut).length = w := by simp [input]

theorem operation {w i : Nat} (a : Nat) (cut : Bool) (lt : i < w) :
    (input w a cut)[i]? = some (row w a cut (i+1)) := by
  rw [input,List.getElem?_map,List.getElem?_range lt];rfl

theorem accepted {w a : Nat} (h : 2*a < w) (cut : Bool) :
    execute [65] (input w a cut) = some (List.replicate w 65) := by
  apply fromTokens (by rw [length,List.length_replicate])
  intro i op hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [length] at lt
  rw [operation a cut lt] at hit
  cases hit
  have safe (d : Nat) (pos : 0 < d) (fits : d ≤ i+1) :
      next ([65]++(List.replicate w 65).take i) (.back d) = some 65 := by
    have eq : [65]++(List.replicate w (65 : UInt8)).take i = List.replicate (i+1) 65 := by
      rw [List.take_replicate,Nat.min_eq_left (by omega),List.replicate_succ];rfl
    rw [eq,next,List.length_replicate,ite_eq_left ⟨pos,fits⟩,
      List.getElem?_replicate,ite_eq_left (by omega)]
  rw [List.getElem?_replicate,ite_eq_left lt,row]
  split
  · exact safe _ (by omega) (by omega)
  · split
    · rfl
    · exact safe _ (by decide) (by omega)

end RCompress.LZ.Wave.Local.Age

namespace RCompress.LZ.Wave.Local.Age

variable {w a i k : Nat} (big : 2*a < w)

include big

theorem along (cut : Bool) (hi : i ≤ 2*a) (lo : 2 < i) :
    parent (input w a cut) i = i-1 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [parent,operation _ _ (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem chain (cut : Bool) (hi : i ≤ 2*a) (lo : k+2 ≤ i) :
    ancestor (input w a cut) k i = i-k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ancestor,ih (by omega),along big cut (by omega) (by omega)];omega

theorem final (positive : 0 < a) (cut : Bool) :
    ancestor (input w a cut) a w = a+1 := by
  have top : parent (input w a cut) w = 2*a := by
    cases w with
    | zero => omega
    | succ w =>
      rw [parent,operation _ _ (Nat.lt_succ_self _),row,ite_eq_left rfl]
      simp only;omega
  have split := Wave.add (input w a cut) 1 (a-1) w
  rw [show 1+(a-1) = a by omega] at split
  rw [split]
  change ancestor (input w a cut) (a-1) (parent (input w a cut) w) = a+1
  rw [top,chain big _ (Nat.le_refl _) (by omega)]
  omega

end RCompress.LZ.Wave.Local.Age

namespace RCompress.LZ.Wave.Local.Age

variable {w a i : Nat} (big : 2*a < w) (pos : 0 < a)

include big pos

theorem critical (cut : Bool) :
    ancestor (input w a cut) a (a+1) = if cut then 0 else 1 := by
  have last : parent (input w a cut) 2 = if cut then 0 else 1 := by
    rw [parent,operation a cut (by omega),row,ite_eq_right (by omega)]
    cases cut <;> simp [show ¬2*a < 2 by omega]
  have first := chain big (k := a-1) (i := a+1) cut (by omega) (by omega)
  rw [show a+1-(a-1) = 2 by omega] at first
  have split := Wave.add (input w a cut) (a-1) 1 (a+1)
  rw [Nat.sub_add_cancel pos,first] at split
  exact split.trans last

theorem whole (cut : Bool) :
    ancestor (input w a cut) (2*a) w = if cut then 0 else 1 := by
  rw [Nat.two_mul,Wave.add,final big pos,critical big pos]

theorem before (cut : Bool) (le : i < w) :
    ancestor (input w a cut) (2*a) i = 0 := by
  by_cases small : i ≤ 2*a
  · have h := descent (accepted big cut) (t := i) (by rw [length];omega) (2*a)
    omega
  · have start : parent (input w a cut) i = 0 := by
      cases i with
      | zero => omega
      | succ i => rw [parent,operation _ _ (by omega),row,
          ite_eq_right (by omega),ite_eq_left (Or.inl (by omega))]
    have le := more (input w a cut) (show 1 ≤ 2*a by omega) i
    exact Nat.eq_zero_of_le_zero (Nat.le_trans le (Nat.le_of_eq start))

end RCompress.LZ.Wave.Local.Age

namespace RCompress.LZ.Wave.Local.Age

theorem boundary {w j : Nat} (big : 2*2^j < w) (cut : Bool) :
    earliest (input w (2^j) cut) ⟨w,j+1⟩ w = if cut then 0 else 1 := by
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  have bound : Wave.high (input w (2^j) cut) (2*2^j) (w-1) = 0 :=
    Nat.eq_zero_of_le_zero (high_iff.mpr fun i le =>
      Nat.le_of_eq (before big pos cut (by omega)))
  have eq : Wave.high (input w (2^j) cut) (2*2^j) w = if cut then 0 else 1 := by
    have split := Wave.high.eq_2 (input w (2^j) cut) (2*2^j) (w-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ w),bound,
      whole big pos,Nat.zero_max] at split
    exact split
  change max (w-w) (Wave.high _ (2^(j+1)) w) = _
  rw [Nat.pow_succ',eq,Nat.sub_self,Nat.zero_max]

end RCompress.LZ.Wave.Local.Age

namespace RCompress.LZ.Wave.Local.Age

theorem sharp {w j : Nat} (big : 2*2^j < w) (cut : Bool) :
    let xs := input w (2^j) cut
    distance xs w j w = horizon w j ∧ uses w j (horizon w j) ∧
    distance xs w (j+1) w = (if cut then w else w-1) ∧
    (Allows ⟨w,j+1⟩ xs ↔ cut) := by
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [distance,final big pos,horizon,Nat.pow_succ',ite_eq_left big,lag,ite_eq_right (by omega)]
    omega
  · rw [useful,horizon,Nat.pow_succ',ite_eq_left big];omega
  · rw [distance,Nat.pow_succ',whole big pos,lag]
    cases cut <;> simp <;> omega
  · let xs := input w (2^j) cut
    have hit := interval (xs := xs) (m := ⟨w,j+1⟩) (s := 0)
      (e := w) (Nat.le_of_eq (length ..).symm)
    have equal : slice xs 0 w = xs := by rw [slice,← show xs.length = w from length ..];simp
    rw [equal,boundary big cut] at hit
    have enough : 0 < w := by omega
    cases cut <;> simpa [enough,xs] using hit

end RCompress.LZ.Wave.Local.Age

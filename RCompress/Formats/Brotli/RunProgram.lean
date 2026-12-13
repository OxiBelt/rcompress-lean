import RCompress.Spec.WidthProgram
import RCompress.Algorithms.RunPricing

namespace RCompress.Brotli.Run
open Wire

def tag (w : Nat) := if w = 0 then 17 else 16
def anchor (before w : Nat) := if w = 0 then before else w
def direct (w n : Nat) := List.replicate n (Op.mk w 0)
def chain (w : Nat) (ds : List Nat) := ds.map (Op.mk (tag w))

def cleared (r : Repetition) (w : Nat) : Repetition := ⟨anchor r.nonzero w,0,0⟩
def fresh (r : Repetition) (w : Nat) :=
  (w = 0 → r.tag ≠ 17) ∧ (w = r.nonzero → r.tag ≠ 16)
def minimum (before w : Nat) := if w = 0 ∨ w = before then 0 else 1

variable {r : Repetition} {w x n : Nat} {ds : List Nat}

theorem literal (r : Repetition) (ok : w ≤ 15) :
    Expands r [⟨w,0⟩] [w] (cleared r w) := by
  have le : w < 16 := by omega
  have one := singleton (a := ⟨w,0⟩) r ⟨by simpa using (show w ≤ 17 by omega),Nat.two_pow_pos _⟩
    (by simp [Op.effect,extend,le,ok])
  simpa [Op.effect,extend,le,cleared,anchor] using one

theorem direct_ok (r : Repetition) (n : Nat) (ok : w ≤ 15) :
    Expands r (direct w n) (List.replicate n w) (if n = 0 then r else cleared r w) := by
  induction n generalizing r with
  | zero => exact .nil _
  | succ n ih =>
    have reset : cleared (cleared r w) w = cleared r w := by
      by_cases zero : w = 0 <;> simp [cleared,anchor,zero]
    have done := (literal r ok).append (ih (cleared r w))
    simpa [direct,reset,List.replicate_succ] using done

theorem radix_ok (w : Nat) : 2 ≤ radix (tag w) ∧ 2^extraBits (tag w) = radix (tag w) := by
  by_cases eq : w = 0 <;> simp [tag,eq,radix,extraBits]

theorem repetition (ok : w ≤ 15) (same : w ≠ 0 → r.nonzero = w) (digit : x < radix (tag w)) :
    let prev := old r (tag w)
    let total := radix (tag w)*(prev-2)+3+x
    Expands r [⟨tag w,x⟩] (List.replicate (total-prev) w) ⟨r.nonzero,tag w,total⟩ := by
  have hi : tag w ≤ 17 := by unfold tag;split <;> omega
  have lo : ¬tag w < 16 := by unfold tag;split <;> omega
  have kind : (if tag w = 16 then r.nonzero else 0) = w := by
    by_cases zero : w = 0
    · simp [zero,tag]
    · simp [tag,zero,same zero]
  have op : (Op.mk (tag w) x).Valid := ⟨hi,by simpa only [(radix_ok w).2] using digit⟩
  have one := singleton r op (by simp only [Op.effect,extend,lo,↓reduceIte,kind];exact ok)
  simpa only [Op.effect,extend,lo,↓reduceIte,kind] using one

theorem chain_ok (ok : w ≤ 15) (notSame : r.tag ≠ tag w) (same : w ≠ 0 → r.nonzero = w)
    (digits : Digits (radix (tag w)) ds n) :
    Expands r (chain w ds) (List.replicate n w) ⟨r.nonzero,tag w,n⟩ := by
  induction digits with
  | first digit =>
    simpa [chain,old,Ne.symm notSame] using repetition ok same digit
  | @more xs n x prior digit ih =>
    have step := repetition (r := ⟨r.nonzero,tag w,n⟩) ok same digit
    simp only [old,↓reduceIte] at step
    have combined := ih.append step
    have bound := positive ⟨r.nonzero,tag w,n⟩ (tag w) x
    have lower : 16 ≤ tag w := by unfold tag;split <;> omega
    simp only [extend,Nat.not_lt_of_ge lower,↓reduceIte,old] at bound
    rw [List.replicate_append_replicate,Nat.add_sub_of_le (by omega :
      n ≤ radix (tag w)*(n-2)+3+x)] at combined
    simpa [chain] using combined

theorem tag_pos (w : Nat) : 16 ≤ tag w := by unfold tag;split <;> omega

def after (s : Repetition) (w count : Nat) := if count = 0 then s else cleared s w

theorem reset (clean : fresh r w) (enough : minimum r.nonzero w ≤ n) :
    (after r w n).nonzero = anchor r.nonzero w ∧
    (after r w n).tag ≠ tag w ∧ (w ≠ 0 → (after r w n).nonzero = w) := by
  rw [after]
  split
  next zero =>
    subst n
    by_cases absent : w = 0
    · simp [anchor,tag,absent,clean.1 absent]
    · have same : w = r.nonzero := by unfold minimum at enough;split at enough <;> omega
      simp [anchor,tag,absent,same.symm,clean.2 same]
  next =>
    by_cases absent : w = 0 <;> simp [cleared,anchor,tag,absent]

def budget (v w n : Nat) := levels (radix (tag w)) (n - minimum v w)

def directCount (v w n k : Nat) := literals (radix (tag w)) n (minimum v w) k

def reps (w count : Nat) := if count = 0 then [] else digits (radix (tag w)) count

def program (v w n k : Nat) :=
  let l := directCount v w n k
  direct w l ++ chain w (reps w (n-l))

theorem parts {v k : Nat} (pos : 0 < n) (ok : k ≤ budget v w n) :
    let l := directCount v w n k
    minimum v w ≤ l ∧ l ≤ n ∧ (reps w (n-l)).length = k ∧
      (n = l ∨ Digits (radix (tag w)) (reps w (n-l)) (n-l)) := by
  have low : minimum v w ≤ n := by unfold minimum;split <;> omega
  have hr := (radix_ok w).1
  have got := valid hr low ok
  have cap : repeats (radix (tag w)) (n-minimum v w) k ≤ n-minimum v w := by
    unfold repeats;split <;> omega
  refine ⟨got.1,(got.2.bound hr).1,?_⟩
  dsimp only [directCount,literals]
  rw [Nat.sub_sub_self (by omega : repeats (radix (tag w)) (n-minimum v w) k ≤ n)]
  rcases attained hr ok with ⟨rfl,zero⟩|⟨_,size,count⟩
  · simp [reps,zero]
  · rw [reps,ite_eq_right (by omega)]
    exact ⟨count,.inr (digits_spec hr _ size)⟩

theorem correct {k : Nat} (clean : fresh r w) (range : w ≤ 15) (pos : 0 < n)
    (ok : k ≤ budget r.nonzero w n) :
    ∃ t, Expands r (program r.nonzero w n k) (List.replicate n w) t ∧
      t.nonzero = anchor r.nonzero w ∧ (t.tag = 0 ∨ t.tag = tag w) := by
  let l := directCount r.nonzero w n k
  obtain ⟨lo,hi,_,form⟩ := parts pos ok
  have first : Expands r (direct w l) (List.replicate l w) (after r w l) := direct_ok r l range
  rcases form with eq|valid
  · change n = l at eq
    have directOnly : program r.nonzero w n k = direct w l := by
      change direct w l ++ chain w (reps w (n-l)) = _
      rw [show n-l = 0 by omega];simp [reps,chain]
    rw [directOnly]
    refine ⟨after r w l,eq.symm ▸ first,(reset clean lo).1,Or.inl ?_⟩
    rw [after,ite_eq_right (by omega)];rfl
  · obtain ⟨mem,ne,active⟩ := reset clean lo
    have rest := chain_ok range ne active valid
    have joined := first.append rest
    rw [List.replicate_append_replicate,Nat.add_sub_of_le hi] at joined
    exact ⟨_,joined,mem,.inr rfl⟩

end RCompress.Brotli.Run

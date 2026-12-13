import RCompress.Algorithms.AdlerWord

namespace RCompress.Adler

def updateWord (x y : Pair) (d n : Nat) :=
  if n < d then
    madd (narrow x) (narrow y) 1 (UInt32.ofNat n)
  else
    let q := n/d
    let moment := (q+1)*(n+(n-d*q))/2
    madd (narrow x) (narrow y) (UInt32.ofNat (q+1)) (UInt32.ofNat moment)

theorem updateWord_eq (x y : Pair) (d n : Nat) :
    updateWord x y d n = narrow (advance x y (n/d) (weight d (n/d) (n%d))) := by
  rw [updateWord];split
  next small =>
    rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,
      show weight d 0 n = n by simp [weight,triangle]]
    exact madd_eq x y 0 _
  next =>
    have h := expression (Nat.mod_add_div n d)
    have e : (n/d+1)*(n+(n-d*(n/d)))/2 = weight d (n/d) (n%d) := by
      rw [← Nat.mod_eq_sub_mul_div,← h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    dsimp only
    rw [e,madd_eq]

def quick (safe : Bool) (d n : Nat) (p s y : Pair) :=
  if n ≤ 258 then endPair safe (updateWord y (diff p s) d n)
  else directly d n p s y

variable {p s y : Pair} {d n : Nat}

theorem generic (a : Reduced p) (b : Reduced s) (c : Reduced y) (pos : 0 < d) :
    quick true d n p s y = directly d n p s y := by
  rw [quick];split
  next fit =>
    have h := wordLimit pos fit c (diff_lt a b)
    rw [updateWord_eq]
    simp only [endPair,narrow,longWord h.1,longWord h.2,directly,reduce]
  next => rfl

theorem live (a : Reduced p) (b : Reduced s) (c : Reduced y) (pos : 0 < d)
    (small : (diff p s).a ≤ 255*d) :
    quick false d n p s y = directly d n p s y := by
  rw [quick];split
  next fit =>
    have h := actual pos fit c (diff_lt a b) small
    have lt := Nat.lt_trans h.1 (by decide : 2^25 < 2^26)
    rw [updateWord_eq]
    simp only [endPair,narrow,shortWord lt,shortWord h.2,directly,reduce]
  next => rfl

theorem reduced (xs : Bytes) : Reduced (run start xs) := by
  rw [show run start xs = reduce (raw start xs) from (defer start _).symm]
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem smallDelta (h xs : Bytes) :
    (diff (run start h) (run start (h++xs))).a ≤ 255*xs.length := by
  have eq (zs : Bytes) : run start zs = reduce (raw start zs) := (defer start _).symm
  rw [eq,eq (h++xs),raw_append]
  exact deltaBound ..

def emitter (safe : Bool) : LZ.Updates Pair := ⟨step,quick safe⟩

theorem verified (safe : Bool) : LZ.Preserves (emitter safe) (run start) := by
  refine ⟨exact.literal,?_⟩
  intro h xs n pos
  simp only [emitter]
  cases safe
  · rw [live (reduced _) (reduced _) (reduced _) pos (smallDelta h xs)]
    exact exact.copy h xs n pos
  · rw [generic (reduced _) (reduced _) (reduced _) pos]
    exact exact.copy h xs n pos

end RCompress.Adler

import RCompress.Checksum.CRC

namespace RCompress.CRC

/-- Basis vector whose first 32 reflected shifts visit each coordinate. -/
def top : Word := BitVec.twoPow 32 31

def horner (c x : Word) (m : Nat) : Word :=
  m.fold (fun i _ v => tick v ^^^ if x.getLsbD i then c else 0#32) 0#32

def product (c x : Word) := horner c x 32

theorem extend (c x : Word) (m : Nat) :
    horner c x (m+1) = tick (horner c x m) ^^^ if x.getLsbD m then c else 0#32 :=
  Nat.fold_succ ..

theorem insert (x : Word) {m : Nat} (small : m < 32) :
    tick (x <<< (32-m)) ^^^ (if x.getLsbD m then top else 0#32) =
      x <<< (32-(m+1)) := by
  have low : (x <<< (32-m)).getLsbD 0 = false := by
    simp [show 0 < 32-m by omega]
  rw [tick,low,ite_eq_right (by decide : ¬false = true),BitVec.xor_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft]
  by_cases last : i = 31
  · subst i
    cases h : x.getLsbD m <;>
      simp [top,show ¬31 < 31-m by omega,
        show 31-(31-m) = m by omega,h]
  · have lt : 1+i < 32 := by omega
    have e : 1+i-(32-m) = i-(32-(m+1)) := by omega
    have test : 1+i < 32-m ↔ i < 32-(m+1) := by omega
    cases x.getLsbD m <;> simp [hi,lt,test,e,top,last]

theorem buildTop (x : Word) {m : Nat} (limit : m ≤ 32) :
    horner top x m = x <<< (32-m) := by
  induction m with
  | zero => rw [BitVec.shiftLeft_eq_zero (by omega)];rfl
  | succ m ih => rw [extend,ih (by omega),insert x limit]

theorem identity (x : Word) : product top x = x := by
  rw [product,buildTop x (Nat.le_refl _)]
  exact BitVec.shiftLeft_zero _

theorem tick_zero : tick 0#32 = 0#32 := rfl

theorem zeroProduct (x : Word) : product 0#32 x = 0#32 := by
  suffices ∀ m, horner 0#32 x m = 0#32 from this _
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp only [extend,ih,tick_zero,ite_self,BitVec.xor_zero]

theorem xorProduct (a b x : Word) :
    product (a ^^^ b) x = product a x ^^^ product b x := by
  suffices ∀ m, horner (a ^^^ b) x m = horner a x m ^^^ horner b x m from this _
  intro m
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    rw [extend,ih,tick_xor,extend,extend]
    cases x.getLsbD m
    · simp
    · simp only [↓reduceIte,BitVec.xor_assoc]
      rw [← BitVec.xor_assoc _ a b,BitVec.xor_comm _ a,BitVec.xor_assoc a]

theorem transport (c x : Word) : product (tick c) x = tick (product c x) := by
  suffices ∀ m, horner (tick c) x m = tick (horner c x m) from this _
  intro m
  induction m with
  | zero => simp [horner,tick_zero]
  | succ m ih =>
    rw [extend,ih,extend,tick_xor]
    cases x.getLsbD m <;> simp [tick_zero]

theorem action (c x : Word) (n : Nat) :
    product (ticks n c) x = ticks n (product c x) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [ticks,ih,transport,ticks]

theorem image (x : Word) (n : Nat) : product (ticks n top) x = ticks n x := by
  rw [action,identity]

end RCompress.CRC

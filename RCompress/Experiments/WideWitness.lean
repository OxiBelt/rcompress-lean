import RCompress.Cost.PositionLimit

namespace RCompress.Zstd.FSE.Wide
open Wire

def runs (bytes : Nat) := 4*bytes-7
def count (b : Nat) := 3*runs b-1
def weights (b : Nat) : Distribution := 31 :: (List.replicate (count b+1) 0 ++ [-1])
def word (b : Nat) :=
  putBound 33 32 ++ (putBound 2 1 ++ zeros (count b) ++ putBound 2 0)
def bytes (b : Nat) := pack (low 4 0 ++ word b)
def description (b : Nat) : Description := ⟨5,weights b⟩

theorem digits {n : Nat} (pos : 0 < n) : (zeros (3*n-1)).length = 2*n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => rw [zeros,ite_eq_left (by decide),low_length]
    | succ k =>
      rw [zeros,ite_eq_right (by omega),List.length_append,low_length,
        show 3*(k.succ+1)-1-3 = 3*k.succ-1 by omega,ih (by omega)]
      omega

theorem shape (b : Nat) : Counts 32 (weights b) (word b) := by
  have endAt : Counts 1 [-1] (putBound 2 0) :=
    .nonzero (x := 0) (by decide) (by decide)
      ((bounded_encoding (by decide)).mpr ⟨by decide,rfl⟩) .done
  have next := Counts.skip (by decide : 0 < 1)
    ((bounded_encoding (by decide : 0 < 1+1)).mpr ⟨by decide,rfl⟩)
    (zeros_spec (count b)) endAt
  exact .nonzero (x := 32) (by decide) (by decide)
    ((bounded_encoding (by decide)).mpr ⟨by decide,rfl⟩) next

theorem sizes {b : Nat} (lo : 2 ≤ b) :
    (bytes b).length = b ∧ (description b).weights.length = symbolBudget b := by
  have enough : 0 < runs b := by unfold runs;omega
  have last : (putBound 2 0).length = 1 := by decide +kernel
  have gap : (putBound 2 1).length = 2 := by decide +kernel
  have start : (putBound 33 32).length = 6 := by decide +kernel
  rw [bytes,pack_length,word]
  simp only [description,weights,List.length_cons,List.length_append,List.length_replicate,
    List.length_nil,low_length,count,digits enough,last,gap,start,symbolBudget]
  unfold runs;omega

theorem model {b : Nat} (lo : 2 ≤ b) :
    DescriptionSpec 8 (symbolBudget b) (description b) (bytes b) := by
  let pad := List.replicate (padding (low 4 0 ++ word b).length) false
  refine ⟨low 4 0,word b,pad,field_iff.mpr ⟨by change 0 < 2^4;decide,rfl⟩,Nat.le_refl _,by change 5 ≤ 8;decide,
    Nat.le_of_eq (sizes lo).2,?_,shape b,?_,unpack_pack _⟩
  · simp [description,multiple,weights]
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)

theorem sharp {b : Nat} (lo : 2 ≤ b) (k : Nat) :
    (∀ d xs n, DescriptionSpec 8 n d xs → xs.length = b →
      d.weights.length ≤ k) ↔ symbolBudget b ≤ k := by
  constructor
  · intro h;exact (sizes lo).2 ▸ h _ _ _ (model lo) (sizes lo).1
  · intro bound d xs n ok eq
    exact Nat.le_trans ok.bound (eq.symm ▸ bound)

end RCompress.Zstd.FSE.Wide

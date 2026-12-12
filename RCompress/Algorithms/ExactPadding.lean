import RCompress.Algorithms.FooterSize

/-! A requested physical padding length includes its own varint. A
    noncanonical high zero group can close a gap at a radix boundary
    with a single legal padding chunk. -/
namespace RCompress.Container.Pad
open Wire SelfSize

def field : Nat → Nat → Bytes
  | 0, _ => []
  | 1,x => [UInt8.ofNat x]
  | k+2,x => UInt8.ofNat (128+x%128) :: field (k+1) (x/128)

theorem length (k x : Nat) : (field k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j => rw [field,List.length_cons,ih]

theorem spells {k x : Nat} (pos : 0 < k) (ok : x < 128^k) :
    Varint.Spells x (field k x) := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      change x < 128 at ok
      have head := Varint.put_spec x
      rw [Varint.put,ite_eq_left ok] at head
      exact head
    | succ j =>
      have step := ih (x := x/128) (by omega)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.pow_succ] at ok;exact ok))
      let b := UInt8.ofNat (128+x%128)
      have tag : b.toNat = 128+x%128 := by
        unfold b;rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      have h := Varint.Spells.more b (by omega) step
      rw [show b.toNat-128+128*(x/128) = x by omega] at h
      exact h

def widthFor (total : Nat) :=
  let k := width (total-1)
  if 1 < k ∧ total-(k-1) < 128^(k-1) then k-1 else k

def Feasible (total k : Nat) :=
  0 < k ∧ k ≤ 9 ∧ k ≤ total ∧ total-k < 128^k

variable {t k : Nat}

theorem at_most (ok : Feasible t k) : width (t-1) ≤ k+1 := by
  apply Varint.size_iff.mpr
  rw [Nat.pow_succ]
  have g := growth k
  unfold Feasible at ok
  omega

theorem smaller (ok : Feasible t k) : widthFor t ≤ k := by
  have upper := at_most ok
  have lower := ok.1
  unfold widthFor
  dsimp only
  split
  · omega
  next no =>
    by_cases eq : width (t-1) = k+1
    · simp only [eq,Nat.add_sub_cancel,ok.2.2.2,and_true] at no
      omega
    · omega

theorem optimal (lo : 0 < t) (hi : t ≤ 2^63+8) : Feasible t (widthFor t) := by
  have candidate : ∃ j, Feasible t j := by
    by_cases small : t < 9
    · exact ⟨1,by unfold Feasible;omega⟩
    · exact ⟨9,by unfold Feasible;omega⟩
  obtain ⟨j,ok⟩ := candidate
  have bound := smaller ok
  have limit := ok.2.1
  have fit := fits (t-1)
  have le : width (t-1) ≤ t := by
    apply Varint.size_iff.mpr
    exact ⟨lo,by have := growth t;omega⟩
  refine ⟨?_,Nat.le_trans bound limit,?_,?_⟩ <;>
    simp only [widthFor] <;> split <;> omega

def payload (total : Nat) := total-widthFor total

def chunk (total : Nat) : Chunk :=
  ⟨field (widthFor total) (payload total),payload total,.padding (payload total)⟩

def put (total : Nat) := (chunk total).lengthField ++ List.replicate (payload total) 0

theorem written (lo : 0 < t) (hi : t ≤ 2^63+8) :
    Chunk.parser.accepts (chunk t) (put t) ∧ (put t).length = t := by
  obtain ⟨pos,limit,inside,fit⟩ := optimal lo hi
  constructor
  · exact Chunk.parser_iff.mpr ⟨⟨spells pos fit,by simp [chunk,length,limit]⟩,
      _,.padding _,List.length_replicate,rfl⟩
  · rw [put,List.length_append,List.length_replicate,chunk]
    simp only [length,payload]
    omega

theorem minimal {c : Chunk} {xs : Bytes} (h : c.Word xs) :
    widthFor xs.length ≤ c.lengthField.length := by
  have bounds := Varint.bound h.1
  have enough := h.1.1.bounds.2
  rw [h.length,Chunk.size]
  exact smaller ⟨bounds.2.1,bounds.2.2,Nat.le_add_right ..,by rw [Nat.add_sub_cancel_left];exact enough⟩

theorem gap : payload 129 = 127 ∧ widthFor 129 = 2 ∧
    ∀ n, width n + n ≠ 129 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro n h
  by_cases small : n < 128
  · have le : width n ≤ 1 := Varint.size_iff.mpr ⟨by decide,small⟩
    omega
  · have ge : ¬width n ≤ 1 := fun le => small (Varint.size_iff.mp le).2
    omega

end RCompress.Container.Pad

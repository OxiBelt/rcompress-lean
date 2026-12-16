import RCompress.Formats.Zstd.Reverse.DeferredBound
import RCompress.Formats.Zstd.Group
import RCompress.Reference.Scalar

namespace RCompress.Zstd.Backward.Deferred
open LZ

def limit (n : Nat) := n+(n-1)+(n-2)
def work (ts : List Token) := (report ts).visits+(pending ts).length

theorem live (ts : List Token) : (pending ts).length ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change (next t (pending ts)).1.length ≤ _
    rw [List.length_cons]
    cases t with
    | lit => simp only [next,literal,List.length_map];omega
    | copy d n =>
      simp only [next,attach,List.length_cons,survivors]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filterMap_le ..) ih)

theorem bound (ts : List Token) : work ts ≤ limit ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have eq : work (t::ts) = work ts + (pending (t::ts)).length := by
      change (pending ts).length + (report ts).visits + _ = _
      rw [work,Nat.add_comm (pending ts).length]
    have num := live (t::ts)
    have three := size (t::ts)
    rw [eq,List.length_cons]
    rw [List.length_cons] at num
    unfold limit at *
    omega

def tail : List Token := [.copy 5 5,.copy 10 5,.copy 15 5]

theorem exampleWork (n : Nat) :
    let ts := List.replicate n (.lit 0) ++ tail
    (pending ts).length = 3 ∧ work ts = limit ts.length := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    let ts := List.replicate n (Token.lit 0) ++ tail
    have len : (pending (.lit 0::ts)).length = (pending ts).length :=
      List.length_map ..
    have eq : work (.lit 0::ts) = work ts + (pending ts).length := by
      rw [work,len,work]
      change (pending ts).length+(report ts).visits+_ = _
      omega
    have old : (pending ts).length = 3 ∧ work ts = limit ts.length := ih
    have wide := live ts
    change _ ∧ work (.lit 0::ts) = limit (.lit 0::ts).length
    refine ⟨len.trans old.1,?_⟩
    rw [eq,List.length_cons,old.2,old.1]
    unfold limit
    omega

theorem sharp (n : Nat) : ∃ ts, ts.length = n ∧ work ts = limit n := by
  match n with
  | 0 => exact ⟨[],rfl,rfl⟩
  | 1 => exact ⟨[.copy 1 3],rfl,rfl⟩
  | 2 => exact ⟨[.copy 1 3,.copy 2 3],rfl,rfl⟩
  | n+3 =>
    have size : (List.replicate n (Token.lit 0) ++ tail).length = n+3 := by simp [tail]
    exact ⟨_,size,(exampleWork n).2.trans (congrArg limit size)⟩

def legal : List Token :=
  List.replicate 5 (Token.lit 0) ++ [.copy 5 5,.lit 0,.copy 10 5,.lit 0,.copy 15 5]

def fees (d : Nat) := (pending legal).map fun x => x.pay ⟨d,2,3⟩ 0

theorem distinguish :
    Expands Group.limits [] legal (List.replicate 22 0) ∧
    fees 1 = [8,8,4] ∧ fees 5 = [5,8,4] ∧ fees 10 = [8,6,4] ∧ fees 15 = [8,8,1] := by
  rw [← LZ.decode_iff]
  decide +kernel

end RCompress.Zstd.Backward.Deferred

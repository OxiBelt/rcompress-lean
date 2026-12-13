import RCompress.Pipeline.RawInterior

namespace RCompress.Brotli.Raw
open Wire Resume

/-- Offered suffix length before input byte i+1, starting just after
    alignment. No byte before the payload end can close this step. -/
def offered (keep : Bool) (e : Environment) (h : History) (last : Bool) (k n : Nat)
    (xs : Bytes) (i : Nat) :=
  let initial := Cursor.mk (pending keep e h last n) []
  (initial.feed k (xs.take i)).suffix.length

theorem retry (keep : Bool) (e : Environment) (h : History) (last : Bool) (k n : Nat)
    (xs : Bytes) (size : xs.length = n) {i : Nat} (short : i < n) :
    offered keep e h last k n xs i = 8*i := by
  have missing := readRaw keep e h last n (xs.take i) (pad := []) (by decide)
  rw [ite_eq_right (by rw [List.length_take];omega : ¬(valid [] ∧ n ≤ (xs.take i).length))] at missing
  have hit : read (pending keep e h last n) (unpack (xs.take i)) = none := missing
  simp only [offered,Cursor.feed,List.nil_append,pump_none hit,unpack_length,List.length_take]
  omega

theorem cost (keep : Bool) (e : Environment) (h : History) (last : Bool) (k n : Nat)
    (xs : Bytes) (size : xs.length = n) :
    ((List.range n).map (offered keep e h last k n xs)).sum = 4*n*(n-1) := by
  have equal : (List.range n).map (offered keep e h last k n xs) =
      (List.range n).map (fun i => 8*i) := List.map_congr_left fun _ mem =>
    retry keep e h last k n xs size (List.mem_range.mp mem)
  rw [equal]
  clear equal size
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton,
      Nat.add_sub_cancel,Nat.mul_sub,Nat.mul_one,Nat.mul_succ 4,Nat.add_mul]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.mul_succ,Nat.succ_mul];omega

end RCompress.Brotli.Raw

import RCompress.Formats.Deflate.DetachWalk
import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.Deflate.Cache
open LZ Detach

theorem late (dict : Array UInt8) (a : Bytes) {b : Nat} (high : 32768 ≤ b) (ts : List Token) :
    walk dict a b ts [] = ts := by
  cases ts with
  | nil => rfl
  | cons => rw [walk,ite_eq_left high];rfl

theorem splitAt (dict : Array UInt8) (a : Bytes) (b : Nat) (pre tail : List Token) :
    walk dict a b (pre++tail) [] =
    walk dict a b pre [] ++ walk dict a (b+(Credit.bill pre).size) tail [] := by
  induction pre generalizing b with
  | nil => rfl
  | cons t ts ih =>
    by_cases high : 32768 ≤ b
    · rw [late _ _ high,late _ _ high,late _ _ (by omega : 32768 ≤ b+(Credit.bill (t::ts)).size)]
    rw [List.cons_append,Detach.advance _ _ _ _ (by omega),Detach.advance _ _ _ _ (by omega),ih,
      Credit.cons,Credit.thenDo,Credit.size,← Nat.add_assoc,List.append_assoc]

theorem unchanged (dict : Array UInt8) (a : Bytes) {b : Nat} {ts : List Token}
    (safe : (Credit.bill ts).seed ≤ b) :
    walk dict a b ts [] = ts := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [Credit.cons,Credit.thenDo,Credit.size] at safe
    by_cases high : 32768 ≤ b
    · exact late _ _ high _
    rw [Detach.advance _ _ _ _ (by omega),ih (by omega : (Credit.bill ts).seed ≤ b+t.size)]
    cases t with
    | lit => rfl
    | copy d n =>
      simp only [Credit.single] at safe
      rw [edit,ite_eq_left (by omega : d ≤ b)];rfl

def opened (dict : Array UInt8) (ts : List Token) (i : Nat) :=
  walk dict (firstPair dict ts) 0 (ts.take i) []

theorem pieces (dict : Array UInt8) (ts : List Token) {i : Nat}
    (safe : (Credit.bill (ts.drop i)).seed ≤ (Credit.bill (ts.take i)).size) :
    detached dict ts = opened dict ts i ++ ts.drop i := by
  have eq := splitAt dict (firstPair dict ts) 0 (ts.take i) (ts.drop i)
  rw [List.take_append_drop,Nat.zero_add,unchanged _ _ safe] at eq
  exact eq

end RCompress.Deflate.Cache

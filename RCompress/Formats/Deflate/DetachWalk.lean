import RCompress.Formats.Deflate.DetachEdit
import RCompress.Formats.Deflate.DetachStart

namespace RCompress.Deflate.Detach
open LZ

/-- Stop at the first token boundary at or beyond the window. -/
def walk (dict : Array UInt8) (first : Bytes) : Nat → List Token → List Token → List Token
  | _, [], rev => rev.reverse
  | b, t::ts, rev =>
    if 32768 ≤ b then rev.reverse ++ (t::ts)
    else walk dict first (b+t.size) ts ((edit dict first b t).reverse ++ rev)

def detached (dict : Array UInt8) (ts : List Token) := walk dict (firstPair dict ts) 0 ts []

theorem accumulator (dict : Array UInt8) (first : Bytes) (b : Nat) (ts rev : List Token) :
    walk dict first b ts rev = rev.reverse ++ walk dict first b ts [] := by
  induction ts generalizing b rev with
  | nil => simp [walk]
  | cons t ts ih =>
    simp only [walk.eq_2]
    split
    next => simp
    next =>
      rw [ih _ (_++rev),ih _ (_++[])]
      simp

theorem advance (dict : Array UInt8) (first : Bytes) {b : Nat} (t : Token)
    (ts : List Token) (low : b < 32768) :
    walk dict first b (t::ts) [] =
      edit dict first b t ++ walk dict first (b+t.size) ts [] := by
  rw [walk,ite_eq_right (Nat.not_le_of_gt low),accumulator]
  simp

theorem dropSeed {h g x : Bytes} {ts : List Token} (valid : Expands limits (h++g) ts x)
    (enough : 32768 ≤ g.length) : Expands limits g ts x := by
  have cut : retain limits.window (h++g) = retain limits.window g := by
    have w : limits.window = 32768 := rfl
    rw [retain,retain,w,List.length_append,List.drop_append,
      List.drop_eq_nil_of_le (by omega),List.nil_append,
      show (h.length+g.length-32768)-h.length = g.length-32768 by omega]
  rw [← expands_trim,cut,expands_trim] at valid
  exact valid

theorem path {dict : Array UInt8} {g out : Bytes} {ts : List Token}
    (ok : Expands limits (dict.toList++g) ts out) :
    Expands limits g (walk dict ((g++out).take 2) g.length ts []) out := by
  induction ts generalizing g out with
  | nil => exact expands_nil.mpr (expands_nil.mp ok)
  | cons t ts ih =>
    by_cases late : 32768 ≤ g.length
    · rw [walk,ite_eq_left late];exact dropSeed ok late
    obtain ⟨x,y,head,tail,rfl⟩ := expands_cons.mp ok
    rw [advance _ _ _ _ (by omega),expands_append,← List.append_assoc]
    rw [List.append_assoc] at tail
    rw [← head.size,← List.length_append]
    exact ⟨_,_,correct head y,ih tail,rfl⟩

theorem preserves {dict : Array UInt8} {out : Bytes} {ts : List Token}
    (ok : Expands limits dict.toList ts out) : Expands limits [] (detached dict ts) out := by
  have extended : Expands limits (dict.toList++[]) ts out := by simpa
  rw [detached,preview_eq ok]
  exact path extended

end RCompress.Deflate.Detach

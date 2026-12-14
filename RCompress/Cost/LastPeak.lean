import RCompress.Formats.Deflate.PrefixRefresh

namespace RCompress.Deflate.Refresh
open LZ Credit

def edge (m : Nat) :=
  List.replicate m (Token.copy 32768 258) ++ [.lit 0,.copy 32768 258]

theorem finalMatch (m b : Nat) (fit : b+m*258 = 32766) :
    boundary b (edge m) = m+2 := by
  induction m generalizing b with
  | zero =>
    have : b = 32766 := by omega
    subst b;rfl
  | succ m ih =>
    have eq : edge (m+1) = .copy 32768 258 :: edge m := by
      rw [edge,List.replicate_succ,List.cons_append,edge]
    rw [Nat.succ_mul] at fit
    simp only [eq,boundary,Token.size,ih (b+258) (by omega)]
    split <;> omega

theorem edgePrice (m : Nat) : (Credit.bill (edge m)).size = m*258+259 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have eq : edge (m+1) = .copy 32768 258 :: edge m := by
      rw [edge,List.replicate_succ,List.cons_append,edge]
    rw [eq,Credit.cons,thenDo,ih,Nat.succ_mul];simp only [single];omega

theorem edgeOk (m : Nat) (h : Bytes) (room : 32768 ≤ h.length) :
    ∃ x, Expands limits h (edge m) x := by
  have step (h : Bytes) (fits : 32768 ≤ h.length) :
      Step limits h (.copy 32768 258) (periodic h 32768 258) :=
    ⟨by decide,periodic_length,periodic_spec (by decide) fits⟩
  induction m generalizing h with
  | zero =>
    have s : Step limits h (.lit 0) [0] := rfl
    exact ⟨_,.cons s (.cons (step (h++[0]) (by simp;omega)) (.nil _))⟩
  | succ m ih =>
    obtain ⟨_,next⟩ := ih (h++periodic h 32768 258) (by rw [List.length_append];omega)
    rw [edge,List.replicate_succ,List.cons_append]
    exact ⟨_,.cons (step h room) next⟩

theorem sharp (h : Bytes) (room : 32768 ≤ h.length) :
    ∃ x, Expands limits h (edge 127) x ∧
      amount (stop limits (edge 127)) (edge 127) = 33025 := by
  obtain ⟨x,valid⟩ := edgeOk 127 h room
  refine ⟨_,valid,?_⟩
  have eq : ∀ m, (edge m).length = m+2 := by intro m;simp [edge]
  rw [amount,stop_eq valid,finalMatch 127 0 (by decide),← eq 127,List.take_length,edgePrice]

end RCompress.Deflate.Refresh

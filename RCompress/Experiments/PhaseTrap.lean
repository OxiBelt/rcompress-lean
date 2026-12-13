import RCompress.Formats.Deflate.Assembly

namespace RCompress.Deflate.Split.Trap
open LZ

def high (lo n : Nat) : Bytes := (List.range' lo n).map UInt8.ofNat
def first := high 144 4
def mid := high 148 31
def last := high 179 7
def input := first ++ mid ++ last
def literal (xs : Bytes) := Piece.fixed (xs.map Token.lit)
def option (x : Piece) := [literal first,x,literal last]

theorem legal {p : Piece} (valid : Valid first mid p) : Chain [] (option p) input := by
  have base : Chain [] [literal first] first := by
    simpa using (Chain.next (h := []) (p := literal first)
      (x := first) (y := []) (LZ.literals limits [] first) .empty)
  have middle : Chain [] [literal first,p] (first++mid) := base.snoc valid
  exact middle.snoc (LZ.literals limits _ last)

theorem reversed :
    (position 0 [.plain mid]+7)/8 = 36 ∧ (position 0 [literal mid]+7)/8 = 37 ∧
    position 0 (option (.plain mid)) = 409 ∧ position 0 (option (literal mid)) = 408 := by
  decide +kernel

theorem bytes :
    (serialize (option (.plain mid))).length = 52 ∧
    (serialize (option (literal mid))).length = 51 := by
  have a := (serialized (legal (p := .plain mid) ⟨rfl,by decide⟩) (by simp [option])).2
  have b := (serialized (legal (p := literal mid) (LZ.literals ..)) (by simp [option])).2
  rw [a,b,reversed.2.2.1,reversed.2.2.2];decide

end RCompress.Deflate.Split.Trap

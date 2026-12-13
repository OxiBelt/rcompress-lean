import RCompress.Formats.Brotli.Staged.FineLengths
import RCompress.Formats.Brotli.Staged.StageMaps

namespace RCompress.Brotli.Staged.Fine
open Wire Run Script

variable {n w k : Nat} {c : Code}

theorem one (hi : w ≤ width) :
    Models width 1 (ask .nat (Grammar.field w)) (Grammar.field w) := by
  apply read_ok
  intro v bs ok
  have le := (Limit.field (Grammar.run_append _ ok [])).2
  simp only [List.append_nil,List.length_nil] at le;omega

def vector (w n : Nat) := repeated (ask .nat (Grammar.field w)) [] n

theorem byField (w n : Nat) (bs : Bits) :
    (Grammar.many (Grammar.field w) n).run bs = (Grammar.fields w n).run bs := by
  change _ = readFields w n bs
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [Grammar.many,Grammar.run_bind,readFields,Grammar.run_field]
    cases readLow w bs with
    | none => rfl
    | some pair =>
      obtain ⟨a,r⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,Grammar.run_bind,ih]
      rfl

theorem vector_ok (hi : w ≤ width) :
    Models width n (vector w n) (Grammar.fields w n) := by
  have model := (one hi).many n
  rw [Nat.one_mul] at model
  exact model.congr (byField _ _)

theorem bit : Models width 1 (ask .bit Grammar.bit) Grammar.bit := by
  apply read_ok
  intro v bs ok
  have := Limit.bit (Grammar.run_append _ ok [])
  simp only [List.append_nil,List.length_nil] at *
  unfold width;omega

theorem maybe (o : Option Code) :
    Models width k (fromOption o) (Grammar.requireSome o) := by
  cases o
  · exact bad_ok
  · exact pure_ok _

def shortBook (limit : Nat) : Plan Code := do
  let count ← ask .nat (Grammar.field 2)
  let ids ← vector (alphabetBits limit) (count+1)
  let skew ← if count = 3 then ask .bit Grammar.bit else pure false
  fromOption (simpleBook limit ids skew)

theorem short_ok (small : n ≤ 2048) : Models width 6 (shortBook n) (simple n) := by
  have size : alphabetBits n ≤ width := by
    rw [alphabetBits];split
    · decide
    · have := (Nat.log2_lt (by omega : n-1 ≠ 0)).mpr (show n-1 < 2^11 by omega)
      unfold width;omega
  rw [shortBook,simple]
  apply (one (by decide : 2 ≤ width)).bind (m := 5)
  intro count _ value
  have total := (Limit.field (Grammar.run_append _ value [])).1
  apply ((vector_ok (n := count+1) size).weaken (m := 4) (by omega)).bind (m := 1)
  intro ids _ _
  dsimp only;split
  · apply bit.bind (m := 0)
    exact fun _ _ _ => maybe _
  · apply (pure_ok _).bind (m := 0) (k := 1)
    exact fun _ _ _ => maybe _

end RCompress.Brotli.Staged.Fine

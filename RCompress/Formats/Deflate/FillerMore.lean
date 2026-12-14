import RCompress.Algorithms.FillerWords
import RCompress.Cost.DrainOptimal

namespace RCompress.Deflate.Splice.Filler
open Wire

def append (s : Writer) (v : Hint) (e : Delta) :=
  Writer.push 64 (Writer.push 64 s (left v e)) (right v e)

theorem inserted {s : Writer} (valid : s.Valid) (v : Hint) (e : Delta) :
    Writer.Limited 64 (append s v e) ∧
      (append s v e).bits = s.bits ++ (block v e).bits 0 false := by
  have l : (left v e).Valid := firstFit v e
  have r : (right v e).Valid := secondFit v e
  obtain ⟨mid,start⟩ := Writer.push_ok (w := 64) valid l
  obtain ⟨ok,eq⟩ := Writer.push_ok (w := 64) mid r
  have size : (right v e).size + 7 ≤ 64 := by rw [right];dsimp;omega
  rw [append]
  exact ⟨⟨ok,Writer.push_size mid size⟩,by rw [eq,start,List.append_assoc,same]⟩

theorem limited {s : Writer} (ok : s.Valid) (v : Hint) (e : Delta) :
    (Writer.push 64 s (left v e)).pending.data < 2^64 ∧
    (append s v e).pending.data < 2^64 := by
  have l : (left v e).Valid := firstFit v e
  have r : (right v e).Valid := secondFit v e
  exact ⟨Writer.push_width ok l (by change 56+7 ≤ 64;decide),
    Writer.push_width (Writer.push_ok ok l).1 r (by rw [right];dsimp;omega)⟩

theorem loadCount (p : Nat) (v : Hint) (e : Delta) :
    Writer.loads (p%8) ((block v e).bits 0 false).length = 2 := by
  rw [price,Writer.loads];split <;> omega

theorem prefixOf (v : Hint) (e : Delta) (p : Nat) :
    ((block v e).bits p false).take 7 = [false,false,true]++low 4 v.val := by
  have eq : ((block v e).bits p false).take 7 =
      false::false::true::((low 5 v.val).take 4) := by
    simp only [block,Piece.bits,data,header,Dynamic.Metadata.bits,desc,Nat.add_sub_cancel_left,
      List.take_succ_cons]
    rw [List.take_append_of_le_length (by simp <;> omega),
      List.take_append_of_le_length (by simp <;> omega),
      List.take_append_of_le_length (by simp <;> omega),
      List.take_append_of_le_length (by simp <;> omega),
      List.take_append_of_le_length (by simp <;> omega)]
  rw [eq,show (low 5 v.val).take 4 = low 4 v.val by rfl]
  rfl

def choose (p : Nat) : Delta := ⟨padding (p+90),Nat.mod_lt _ (by decide)⟩

theorem aligns (p : Nat) (v : Hint) :
    (p+((block v (choose p)).bits p false).length)%8 = 0 := by
  rw [price,choose];simp [padding];omega

theorem shortest {p n : Nat} (v : Hint) (enough : 90 ≤ n) (stop : (p+n)%8 = 0) :
    ((block v (choose p)).bits p false).length ≤ n := by
  rw [price]
  have extra := padding_min (n := p+90) (k := n-90) (by omega)
  change 90+padding (p+90) ≤ n;omega

end RCompress.Deflate.Splice.Filler

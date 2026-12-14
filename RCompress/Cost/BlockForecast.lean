import RCompress.Formats.Zstd.PatchFixed
import RCompress.Algorithms.AliasPeek
import RCompress.Algorithms.AliasCount

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

/-- The source argument reads a bounded interval relative to the
    current block. A result is a length saving, not a validity check. -/
def predict (p : Rule) (kind n : Nat) (fetch : Nat → Nat → Bytes) : Nat :=
  if kind = 2 then
    match note (fetch 0 5) with
    | none => 0
    | some (h,d) =>
      let i := d+h.packed
      if i ≤ n then d-width h + gain p (fetch i 2) else 0
  else 0

def forecast (p : Rule) (b : Block) :=
  predict p b.kind b.payload.length (fun i n => (b.payload.drop i).take n)

theorem exact_forecast (p : Rule) (b : Block) :
    forecast p b + (patch p b).bytes.length = b.bytes.length := by
  rw [forecast,predict,patch,Block.length,Block.length]
  split
  next kind =>
    rw [List.drop_zero]
    cases found : divide b.payload with
    | none =>
      cases hit : note (b.payload.take 5) with
      | none => simp
      | some v =>
        obtain ⟨h,d⟩ := v
        have short := absent found hit
        simp [Nat.not_le.mpr short]
    | some v =>
      obtain ⟨h,a,r⟩ := v
      obtain ⟨len,head,ok,eq⟩ := divide_iff.mp found
      rw [eq,located ok]
      have sizeEq : head.length+h.packed = (head++a).length := by rw [List.length_append,len]
      have le : width h ≤ head.length := by rw [← size];exact (least ok).2.1
      have bills := discount p r
      simp only [sizeEq,List.drop_left]
      simp only [edit,List.length_append,size]
      split <;> omega
  next => simp

def range (a : Array UInt8) (i n j m : Nat) :=
  (a.extract (i+j) (i+j+min m (n-j))).toList

theorem peek (a : Array UInt8) (i n j m : Nat) :
    range a i n j m = (((a.toList.drop i).take n).drop j).take m := by
  simp only [range,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left,
    List.drop_take,List.take_take,List.drop_drop]

theorem limit (a : Array UInt8) (i n j m : Nat) : (range a i n j m).length ≤ m := by
  rw [peek,List.length_take];omega

def indexed (p : Rule) (a : Array UInt8) (kind i n : Nat) :=
  predict p kind n (range a i n)

theorem indexed_exact {a : Array UInt8} {b : Block} {i n : Nat}
    (slice : (a.toList.drop i).take n = b.payload) (len : b.payload.length = n) (p : Rule) :
    indexed p a b.kind i n + (patch p b).bytes.length = b.bytes.length := by
  have eq : range a i n = fun j m => (b.payload.drop j).take m := by
    funext j m;rw [peek,slice]
  rw [indexed,eq,← len]
  exact exact_forecast ..

end RCompress.Zstd.Compact

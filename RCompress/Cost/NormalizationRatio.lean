import RCompress.Cost.SequenceFloor
import RCompress.Cost.ProjectionLimit

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

def scale : Rule → Nat
  | .firstByte => 7
  | .numeric => 5

def Limit (p : Rule) (overhead source target : Nat) :=
  scale p * source + 3*overhead ≤ (scale p + 3)*target

variable {p : Rule} {c : Context} {s t : Tracks} {h out : Bytes}
  {b : Block} {bs : List Block}

theorem limit_refl (p : Rule) (n : Nat) : Limit p n n n := by
  rw [Limit,Nat.add_mul];exact Nat.le_refl _

theorem limit_add {a b c x y z : Nat} (one : Limit p a b c) (two : Limit p x y z) :
    Limit p (a+x) (b+y) (c+z) := by
  unfold Limit at *
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

theorem limit_mono {a b c x : Nat} (one : Limit p a b c) (le : x ≤ a) :
    Limit p x b c := by unfold Limit at *;omega

theorem block_limit (ok : AllowsPart p c s h b out t) :
    Limit p 0 b.bytes.length (patch p b).bytes.length := by
  cases ok with
  | raw plain =>
    have kind : b.kind ≠ 2 := by cases plain <;> simp
    rw [patch,ite_eq_right kind]
    exact limit_mono (limit_refl ..) (Nat.zero_le _)
  | @coded a r pool book qs tables out reps kind eq lit seq run cap =>
    cases lit with
    | @block head hdr data _ _ rule len _ =>
      have got := (divide_iff (r := r) (xs := b.payload)).mpr ⟨len,_,rule,eq⟩
      obtain ⟨valid,_,charge⟩ := least rule
      have floor := valid.bound.2.1
      rw [Wire.unpack_length] at floor
      have bound := (Seq.Count.length p r).2
      obtain ⟨tail,first⟩ := minimum_tail seq
      rw [Limit,Block.length,Block.length,patch,ite_eq_left kind,got]
      simp only [edit,eq,List.length_append]
      cases p with
      | numeric => simp only [scale];omega
      | firstByte =>
        simp only [scale]
        rcases first rfl with fixed|three
        · rw [fixed] at tail ⊢;omega
        · omega

theorem body_limit (ok : Execution p c s h bs out t) :
    Limit p 0 (body bs).length (body (bs.map (patch p))).length := by
  induction ok with
  | nil => exact limit_refl _ 0
  | cons first _ ih =>
    have both := limit_add (block_limit first) ih
    simpa only [body,List.flatMap_cons,List.map_cons,List.length_append] using both

end RCompress.Zstd.Compact

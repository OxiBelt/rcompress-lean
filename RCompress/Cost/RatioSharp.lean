import RCompress.Experiments.RatioSeries

namespace RCompress.Zstd.Compact.Ratio
open Seq.Count Retarget.Archive

theorem once {bs : List Block} (ok : BlockStream 131072 bs (body bs)) (p : Rule) :
    project p (input bs) = some (input (bs.map (patch p))) := by
  have spec := wire ok
  have len := spec.progress
  have ne : input bs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have head := spec.read []
  rw [List.append_nil] at head
  have prefixOk : HeaderSpec settings plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have headEq : original (input bs) = plainHeader.bytes := original_eq prefixOk (body bs)
  rw [project,ite_eq_right ne]
  cases e : (input bs).length / 8 with
  | zero => omega
  | succ n =>
    have done : sweep p (input bs).length n [] = some [] := by cases n <;> simp [sweep]
    rw [sweep,ite_eq_right ne,readWith_eq (Nat.le_refl _),head]
    simp only [Option.bind_eq_bind,Option.bind_some,done,Option.pure_def,emit,headEq,
      List.append_nil,Option.some.injEq]
    simp [trailer,input]

theorem copies_size (block : Bool → Block) (f : Block → Block) (k : Nat)
    (len : ∀ b, (f (block b)).bytes.length = k) (n : Nat) :
    (body ((copies block n).map f)).length = k*(n+1) := by
  induction n with
  | zero =>
    rw [show copies block 0 = [block true] from rfl]
    simp [body,len]
  | succ n ih =>
    rw [advance,List.map_cons,show body (f (block false)::(copies block n).map f) =
      (f (block false)).bytes++body ((copies block n).map f) from rfl,List.length_append,
      len,ih,Nat.mul_succ k (n+1),Nat.add_comm]

theorem lead (x y : Block) (bs : List Block) :
    (input (x::y::bs)).length = 6+x.bytes.length+y.bytes.length+(body bs).length := by
  have sz : plainHeader.bytes.length = 6 := by decide +kernel
  simp only [input,body,List.flatMap_cons,List.length_append,sz];omega

theorem rates (n : Nat) :
    (input (standard n)).length = 33+10*n ∧
    (input ((standard n).map (patch .firstByte))).length = 27+7*n := by
  have source := copies_size againBlock id 10 (by intro b;cases b <;> decide +kernel) n
  rw [List.map_id] at source
  have target := copies_size againBlock (patch .firstByte) 7
    (by intro b;cases b <;> decide +kernel) n
  have fixed : history.bytes.length = 4 ∧ (start false).bytes.length = 13 ∧
      (patch .firstByte history).bytes.length = 4 ∧ (patch .firstByte (start false)).bytes.length = 10 :=
    by decide +kernel
  simp only [standard,List.map_cons,lead,source,target];omega

theorem silent_rates (n : Nat) :
    (input (numeric n)).length = 14+8*n ∧
    (input ((numeric n).map (patch .numeric))).length = 11+5*n := by
  have source := copies_size silent id 8 (by intro b;cases b <;> decide +kernel) n
  rw [List.map_id] at source
  have target := copies_size silent (patch .numeric) 5
    (by intro b;cases b <;> decide +kernel) n
  have sz : plainHeader.bytes.length = 6 := by decide +kernel
  simp only [numeric,input,List.length_append,source,target,sz];omega

/-- The scaled excess above the universal lower ratio is smaller
    than any positive reciprocal tolerance. The source is accepted. -/
theorem approach (d : Nat) :
    ∃ xs ys out : Bytes, decode http out.length xs = some out ∧
      project .firstByte xs = some ys ∧ out ≠ [] ∧
      10*ys.length = 7*xs.length+39 ∧ 39*d < xs.length := by
  let n := 4*d
  refine ⟨_,_,zeros (10+3*n),?_,once (ordinary_wire n) .firstByte,?_,?_,?_⟩
  · simpa [zeros] using decoded n
  · exact List.ne_nil_of_length_pos (by simp [zeros];omega)
  · have := rates n;omega
  · have := rates n;unfold n at *;omega

theorem silent_approach (d : Nat) :
    ∃ xs ys, decodeWith .numeric http 0 xs = some [] ∧
      project .numeric xs = some ys ∧
      8*ys.length = 5*xs.length+18 ∧ 18*d < xs.length := by
  refine ⟨_,_,decoded_numeric (3*d),once (silent_wire _) .numeric,?_,?_⟩ <;>
    have := silent_rates (3*d) <;> omega

end RCompress.Zstd.Compact.Ratio

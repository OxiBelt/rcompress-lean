import RCompress.Cost.NormalizationRatio

namespace RCompress.Zstd.Compact
open Seq.Count Retarget.Archive

variable {p : Rule} {cfg : Policy} {f : Frame} {fs : List Frame}
  {upper fuel : Nat} {xs ys out : Bytes}

theorem frame_limit (spec : FrameSpec f xs) (ok : Output p cfg f out) (tail : Bytes) :
    Limit p 6 xs.length (emit p f (xs++tail)).length := by
  have bound := spec.progress
  cases spec with
  | skip lo hi tag len =>
    rw [emit,keep_skip (.skip lo hi tag len)]
    exact limit_mono (limit_refl ..) (by omega)
  | @standard h bs cs head data tr hdr wire ending =>
    cases ok with
    | standard win dict run size sum =>
      have minimum : 6 ≤ head.length := by
        obtain ⟨r,_,_,rfl⟩ := header_shape.mp hdr
        exact r.size_range.1
      have pre : original (head++data++tr++tail) = head := by
        simp only [List.append_assoc,original_eq hdr]
      rw [emit,pre,end_field ending,stream_shape wire]
      simp only [List.length_append]
      exact limit_mono
        (limit_add (limit_add (limit_refl p head.length) (body_limit run)) (limit_refl p tr.length))
        (by omega)

theorem sweep_limit (wire : Series fs xs) (ok : Joined (Output p cfg) fs out)
    (bound : xs.length ≤ upper) (done : sweep p upper fuel xs = some ys) :
    Limit p (6*fs.length) xs.length ys.length := by
  induction wire generalizing fuel out ys with
  | empty =>
    have eq : sweep p upper fuel [] = some [] := by cases fuel <;> simp [sweep]
    rw [eq] at done;cases done;exact limit_refl p 0
  | @cons f fs x xs first _ ih =>
    have ne : x++xs ≠ [] := List.ne_nil_of_length_pos (by
      have := first.progress
      rw [List.length_append];omega)
    cases ok with
    | cons result more =>
      cases fuel with
      | zero => simp [sweep,ne] at done
      | succ n =>
        rw [sweep,ite_eq_right ne,readWith_eq bound,first.read] at done
        simp only [Option.bind_eq_bind,Option.bind_some] at done
        obtain ⟨rest,hit,eq⟩ := Option.bind_eq_some_iff.mp done
        cases eq
        rw [List.length_append] at bound
        have next := ih more (by omega) hit
        rw [List.length_append,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 6]
        exact limit_add (frame_limit first result xs) next

theorem ratio (wire : Series fs xs) (ok : Joined (Output p cfg) fs out)
    (hit : project p xs = some ys) :
    scale p*xs.length + 18*fs.length ≤ (scale p+3)*ys.length := by
  rw [project,ite_eq_right (sound hit).1] at hit
  have cost := sweep_limit wire ok (Nat.le_refl _) hit
  rw [Limit,← Nat.mul_assoc 3 6] at cost
  exact cost

theorem strict_ratio {k : Nat} (ok : decode cfg k xs = some out) (hit : project .firstByte xs = some ys) :
    7*xs.length+18 ≤ 10*ys.length := by
  obtain ⟨sem,_⟩ := (decode_iff cfg ..).mp ok
  obtain ⟨ne,fs,wire,run⟩ := standard.mpr sem
  have bill := ratio wire run hit
  cases wire with
  | empty => contradiction
  | cons => simp only [scale,List.length_cons] at bill;omega

theorem numeric_ratio {k : Nat} (ok : decodeWith .numeric cfg k xs = some out)
    (hit : project .numeric xs = some ys) :
    5*xs.length+18 ≤ 8*ys.length := by
  obtain ⟨⟨ne,fs,wire,run⟩,_⟩ := decode_with.mp ok
  have bill := ratio wire run hit
  cases wire with
  | empty => contradiction
  | cons => simp only [scale,List.length_cons] at bill;omega

end RCompress.Zstd.Compact

import RCompress.Formats.Zstd.StreamStep

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

variable {p : Policy} {h : Header} {src : Sources}

theorem body {ring : Ring} {s : Tracks} {pre xs out : Bytes} {k : Nat}
    (ok : ring.Growing src.ceiling pre) :
    consume p k (.payload (running h src s ring pre)) xs = some out ↔
    ∃ blocks raw tail ys t z,
      BlockStream h.window blocks raw ∧ Decoded src.ctx s pre blocks ys t ∧
      ys.length ≤ k ∧ xs = raw ++ tail ∧
      closing p (k-ys.length) h (pre++ys) tail = some z ∧ out = ys++z := by
  rw [blockStep ok]
  constructor
  · rintro ⟨b,word,rest,a,u,c,shape,input,step,small,advance,output⟩
    have size : 0 < word.length := by rw [(Block.shape_iff.mp shape).2,Block.length];omega
    cases last : b.last with
    | true =>
      rw [last,nextMode,ite_eq_left rfl] at advance
      have done := Decoded.cons step (.nil u (pre ++ a))
      rw [List.append_nil] at done
      exact ⟨_,_,_,_,_,_,.last shape last,done,small,input,advance,output⟩
    | false =>
      have next := ok.bulk a.toArray
      rw [List.toList_toArray] at next
      rw [last,nextMode,ite_eq_right (by decide : ¬false = true),Option.bind_some] at advance
      obtain ⟨bs,raw,tail,ys,t,z,wire,run,bound,consumed,done,made⟩ :=
        (body next).mp advance
      rw [List.append_assoc,Nat.sub_sub] at done
      refine ⟨_,_,tail,_,_,z,.more shape last wire,.cons step run,?_,?_,?_,?_⟩
      · rw [List.length_append];omega
      · rw [input,consumed,List.append_assoc]
      · rw [List.length_append];exact done
      · rw [output,made,List.append_assoc]
  · rintro ⟨bs,raw,tail,ys,t,z,wire,run,bound,input,done,output⟩
    cases wire with
    | @last b word shape last =>
      cases run with
      | cons step next =>
        cases next
        simp only [List.append_nil] at bound done output
        refine ⟨_,_,tail,_,_,z,shape,input,step,bound,?_,output⟩
        rw [last,nextMode,ite_eq_left rfl];exact done
    | @more b word blocks raw shape last wire =>
      cases run with
      | @cons _ u _ _ _ _ a ys step after =>
        have size : 0 < word.length := by rw [(Block.shape_iff.mp shape).2,Block.length];omega
        have next := ok.bulk a.toArray
        rw [List.toList_toArray] at next
        rw [List.length_append] at bound
        refine ⟨b,word,raw++tail,a,u,ys++z,shape,by rw [input,List.append_assoc],step,by omega,?_,
          by rw [output,List.append_assoc]⟩
        rw [last,nextMode,ite_eq_right (by decide : ¬false = true),Option.bind_some]
        apply (body next).mpr
        refine ⟨_,_,tail,_,_,z,wire,after,by omega,rfl,?_,rfl⟩
        rw [Nat.sub_sub,List.append_assoc]
        rwa [List.length_append] at done
termination_by xs.length
decreasing_by
  all_goals rw [input];simp only [List.length_append];omega

end RCompress.Zstd.Incremental

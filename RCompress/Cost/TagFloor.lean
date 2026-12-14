import RCompress.Cost.CodingFloor
import RCompress.Formats.Brotli.Header

namespace RCompress.Brotli.Limit.Floor
open Wire

def Shape (last : Bool) (k : Kind) (n : Nat) : Prop :=
  match k with
  | .done => last = true ∧ n = 2
  | .metadata _ => n%8 = 6 ∨ n%8 = 7
  | .raw m => last = false ∧ 0 < m ∧ (n = 20 ∨ 67 ≤ m)
  | .coded _ => 20 ≤ n

variable {bs r : Bits} {n : Nat} {h : Header} {last : Bool}

theorem metadata (ok : skipped.run bs = some (n,r)) :
    ∃ i, bs.length = 3+8*i+r.length := by
  rw [skipped,Grammar.run_bind] at ok
  obtain ⟨⟨b,x⟩,a,next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · contradiction
  rw [Grammar.run_bind] at next
  obtain ⟨⟨i,y⟩,v,after⟩ := Option.bind_eq_some_iff.mp next
  have one := bit a
  have two := (field v).2
  dsimp only at after
  split at after
  · cases after;exact ⟨0,by omega⟩
  rw [Grammar.run_bind] at after
  obtain ⟨⟨_,_⟩,value,done⟩ := Option.bind_eq_some_iff.mp after
  have more := (field value).2
  dsimp only at more done
  split at done
  · contradiction
  cases done;exact ⟨i,by omega⟩

theorem detail (ok : (details last).run bs = some (h,[])) :
    Shape h.last h.kind ((if last then 2 else 1)+bs.length) := by
  rw [details,Grammar.run_bind] at ok
  obtain ⟨⟨i,y⟩,got,next⟩ := Option.bind_eq_some_iff.mp ok
  have introCost := (field got).2
  dsimp only at next
  split at next
  · rw [Grammar.run_bind] at next
    obtain ⟨⟨_,_⟩,info,endEq⟩ := Option.bind_eq_some_iff.mp next
    cases endEq
    obtain ⟨_,len⟩ := metadata info
    rw [List.length_nil] at len
    cases last <;> simp only [Shape,Bool.false_eq_true,↓reduceIte] <;> omega
  · rw [Grammar.run_bind] at next
    obtain ⟨⟨x,t⟩,num,more⟩ := Option.bind_eq_some_iff.mp next
    have cost := (field num).2
    dsimp only at cost more
    split at more
    · contradiction
    next normal =>
      split at more
      next yes =>
        cases more
        subst last
        simp only [Shape,↓reduceIte]
        omega
      next no =>
        rw [Grammar.run_bind] at more
        obtain ⟨⟨raw,u⟩,tag,done⟩ := Option.bind_eq_some_iff.mp more
        have one := bit tag
        dsimp only at one done
        have far : i = 0 ∨ 67 ≤ x+1 := by
          by_cases z : i = 0
          · exact .inl z
          · have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
              (show 7 ≤ 12+4*i by omega)
            exact .inr (by omega)
        split at done <;> cases done <;> rw [List.length_nil] at one <;>
          simp only [Shape,Bool.eq_false_iff.mpr no,Bool.false_eq_true,↓reduceIte,true_and] <;> omega

theorem tag (ok : header.accepts h bs) : Shape h.last h.kind bs.length := by
  have read := header.run_append ok []
  rw [List.append_nil,header,Grammar.run_bind] at read
  obtain ⟨⟨_,_⟩,a,b⟩ := Option.bind_eq_some_iff.mp read
  have one := bit a
  dsimp only at b
  split at b
  · rw [Grammar.run_bind] at b
    obtain ⟨⟨_,t⟩,flag,more⟩ := Option.bind_eq_some_iff.mp b
    have len := bit flag
    dsimp only at len more
    split at more
    · cases more; simp [Shape,one,len]
    · rw [show bs.length = (if true then 2 else 1)+t.length by simp;omega]
      exact detail more
  · rw [one]; exact detail b

end RCompress.Brotli.Limit.Floor

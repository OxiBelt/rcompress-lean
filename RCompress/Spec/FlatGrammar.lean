import RCompress.Spec.LengthFields

namespace RCompress.Brotli.Run
open Wire PrefixCode

def Flat (c : Code) := ∀ i < 256, c.Active i ∧ (c.word i).length = 8

variable {xs rest : Bits} {n k h : Nat} {ws ids : List Nat} {c : Code}

theorem complete_inv (built : complete h ws = some c) :
    ∃ fit : Fits ws h, used ws h = 2^h ∧ c = .regular (fastBook .shorterFirst ws fit) := by
  rw [complete] at built
  split at built
  next fit =>
    split at built
    · cases built;exact ⟨fit,by assumption,rfl⟩
    · contradiction
  next => contradiction

theorem size_cap (fit : Fits ws h) (i : Nat) :
    (Code.word (.regular (fastBook .shorterFirst ws fit)) i).length ≤ h := by
  change (word .shorterFirst ws i).length ≤ _
  rw [book_size]
  by_cases inside : 0 < width ws i
  · exact (width_spec inside).depth_le fit
  · omega

theorem simple_cap {skew : Bool} (ok : simpleBook n ids skew = some c) :
    (c.word 0).length ≤ 3 := by
  unfold simpleBook at ok
  split at ok
  · split at ok
    · cases ok;exact Nat.zero_le _
    obtain ⟨fit,_,rfl⟩ := complete_inv ok
    exact size_cap fit _
  · contradiction

theorem simple_impossible (flat : Flat c)
    (got : (simple n).run xs = some (c,rest)) : False := by
  rw [simple,Grammar.run_bind] at got
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at next
  split at next <;> rw [Grammar.run_bind] at next
  all_goals
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
    have cap := simple_cap (require done).1
    have := (flat 0 (by decide)).2
    omega

theorem allEight (flat : Flat c) (built : complete 15 ws = some c) (n : ws.length ≤ 256) :
    ws = List.replicate 256 8 := by
  obtain ⟨fit,_,rfl⟩ := complete_inv built
  have active (i) (lt : i < 256) : width ws i = 8 := by
    have cost := (flat i lt).2
    change (word .shorterFirst ws i).length = 8 at cost
    rwa [book_size] at cost
  apply List.ext_getElem
  · have := width_pos (show 0 < width ws 255 by rw [active _ (by decide)];decide)
    rw [List.length_replicate];omega
  · intro i left right
    have eq := active i (by omega)
    rw [width,List.getElem?_eq_getElem left,Option.getD_some] at eq
    rw [eq,List.getElem_replicate]

def witness (s : Nat) (es : List Nat) (code : Code) (ops : List Op) :=
  low 2 s ++ fields es ++ encode code ops

theorem recover (flat : Flat c) (wire : (prefixCode 256).accepts c xs) :
    ∃ s es code ops t, s ≤ 3 ∧ buildCL s es = some code ∧
      Supported code ops ∧ Expands {} ops (List.replicate 256 8) t ∧
      xs = witness s es code ops := by
  have ok := Grammar.run_append _ wire []
  rw [List.append_nil,prefixCode,Grammar.run_bind,Grammar.run_field] at ok
  obtain ⟨⟨s,data⟩,mode,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨le,rfl⟩ := readLow_iff.mp mode
  dsimp only at more
  split at more
  · exact False.elim (simple_impossible flat more)
  rw [complex,Grammar.run_bind] at more
  obtain ⟨⟨code,bits⟩,price,body⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨es,_,_,header,rfl⟩ := length_inverse price
  dsimp only at body
  rw [Grammar.run_bind] at body
  obtain ⟨⟨lens,tail⟩,run,done⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨built,rfl⟩ := require done
  obtain ⟨cap,ops,t,program,on,eq⟩ := inverse run
  have same := allEight flat built cap
  rw [same] at program
  exact ⟨s,es,code,ops,t,by omega,header,on,program,
    by rw [eq,List.append_nil,witness,List.append_assoc]⟩

end RCompress.Brotli.Run

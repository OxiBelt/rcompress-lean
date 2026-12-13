import RCompress.Formats.Zstd.StreamFrame

namespace RCompress.Zstd.Incremental
open Wire

variable {p : Policy} {xs out : Bytes} {k : Nat} {seen : Bool}

theorem ended (p : Policy) (k : Nat) (seen : Bool) :
    consume p k (.frames seen) [] = if seen then some [] else none := rfl

theorem sound {xs out : Bytes} {k : Nat} {seen : Bool}
    (ok : consume p k (.frames seen) xs = some out) :
    (seen = true ∨ xs ≠ []) ∧ out.length ≤ k ∧
      ∃ fs, Series fs xs ∧ Joined (FrameOutput p) fs out := by
  by_cases nil : xs = []
  · subst xs
    rw [ended] at ok
    split at ok
    next yes =>
      cases ok
      exact ⟨.inl yes,Nat.zero_le _,_,.empty,.nil⟩
    next => contradiction
  obtain ⟨_,pre,tail,a,z,spec,decoded,input,small,run,rfl⟩ := (first nil).mp ok
  have less : tail.length < xs.length := by
    have := spec.progress
    rw [input,List.length_append];omega
  obtain ⟨_,bound,_,grammar,sem⟩ := sound run
  refine ⟨.inr nil,by rw [List.length_append];omega,?_⟩
  rw [input]
  exact ⟨_,.cons spec grammar,.cons decoded sem⟩
termination_by xs.length

theorem complete {fs : List Frame} (frames : Series fs xs) (sem : Joined (FrameOutput p) fs out)
    (bound : out.length ≤ k) (nonempty : seen = true ∨ xs ≠ []) :
    consume p k (.frames seen) xs = some out := by
  induction frames generalizing seen k out with
  | empty =>
    cases sem
    rw [ended,ite_eq_left (nonempty.resolve_right (by simp))]
  | @cons f fs x xs spec frames ih =>
    cases sem with
    | @cons _ _ a b one rest =>
      rw [List.length_append] at bound
      have ne : x++xs ≠ [] := by
        have := spec.progress
        intro eq
        have sz := congrArg List.length eq
        rw [List.length_append,List.length_nil] at sz;omega
      exact (first ne).mpr ⟨_,_,_,_,_,spec,one,rfl,by omega,ih rest (by omega) (.inl rfl),rfl⟩

theorem file_exact {packets : List Bytes} :
    file p k packets = some out ↔ Stream p packets.flatten out ∧ out.length ≤ k := by
  rw [partition]
  constructor
  · intro ok
    obtain ⟨seen,limit,frames⟩ := sound ok
    exact ⟨⟨seen.resolve_left (by decide),frames⟩,limit⟩
  · rintro ⟨⟨ne,_,grammar,sem⟩,bound⟩
    exact complete grammar sem bound (.inr ne)

theorem file_eq (p : Policy) (k : Nat) (packets : List Bytes) :
    file p k packets = Zstd.decode p k packets.flatten := by
  apply Option.ext
  intro out
  rw [file_exact,decode_iff]

end RCompress.Zstd.Incremental

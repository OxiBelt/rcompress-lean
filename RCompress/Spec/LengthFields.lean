import RCompress.Spec.ProgramInverse

namespace RCompress.Brotli.Run
open Wire PrefixCode

variable {xs tail : Bits} {k n space : Nat} {es : List Nat} {c : Code}

theorem small_exact (ok : smallWidth.run xs = some (k,tail)) :
    k ≤ 5 ∧ xs = putSmall k ++ tail := by
  rw [smallWidth,Grammar.run_bind,Grammar.run_field] at ok
  obtain ⟨⟨v,ys⟩,read,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lt,rfl⟩ := readLow_iff.mp read
  have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · cases more;exact ⟨by decide,rfl⟩
  · cases more;exact ⟨by decide,rfl⟩
  · cases more;exact ⟨by decide,rfl⟩
  · rcases ys with _|⟨a,ys⟩
    · contradiction
    cases a with
    | false => cases more;exact ⟨by decide,rfl⟩
    | true =>
      rcases ys with _|⟨b,ys⟩
      · contradiction
      cases b <;> cases more <;> exact ⟨by decide,rfl⟩

def fields (es : List Nat) := es.flatMap putSmall

theorem fields_inverse (got : (clLengths n space).run xs = some (es,tail)) :
    es.length ≤ n ∧ (∀ k ∈ es, k ≤ 5) ∧ xs = fields es ++ tail := by
  induction n generalizing space xs es with
  | zero => cases got;exact ⟨Nat.le_refl _,by simp,rfl⟩
  | succ n ih =>
    rw [clLengths] at got
    split at got
    · cases got;exact ⟨Nat.zero_le _,by simp,rfl⟩
    rw [Grammar.run_bind] at got
    obtain ⟨⟨v,data⟩,read,next⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨price,rfl⟩ := small_exact read
    dsimp only at next
    split at next
    · contradiction
    rw [Grammar.run_bind] at next
    obtain ⟨⟨_,_⟩,run,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    obtain ⟨len,fit,rfl⟩ := ih run
    exact ⟨Nat.succ_le_succ len,List.forall_mem_cons.mpr ⟨price,fit⟩,(List.append_assoc ..).symm⟩

theorem length_inverse (got : (lengthCode k).run xs = some (c,tail)) :
    ∃ es, es.length ≤ 18-k ∧ (∀ w ∈ es, w ≤ 5) ∧
      buildCL k es = some c ∧ xs = fields es ++ tail := by
  rw [lengthCode,Grammar.run_bind] at got
  obtain ⟨⟨es,data⟩,read,done⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨len,fit,word⟩ := fields_inverse read
  obtain ⟨code,rfl⟩ := require done
  exact ⟨es,len,fit,code,word⟩

theorem small_cost (k : Nat) : 2 ≤ (putSmall k).length ∧
    (k = 1 → (putSmall k).length = 4) := by
  rcases k with _|(_|(_|(_|(_|k)))) <;> simp [putSmall]

theorem fields_cost (es : List Nat) :
    2*es.length ≤ (fields es).length ∧
    (1 ∈ es → 2*es.length+2 ≤ (fields es).length) := by
  induction es with
  | nil => simp [fields]
  | cons k es ih =>
    change _ ≤ (putSmall k ++ fields es).length ∧ _
    have eq : fields (k::es) = putSmall k ++ fields es := rfl
    rw [eq,List.length_append,List.length_cons,List.mem_cons]
    have := small_cost k
    refine ⟨by omega,?_⟩
    rintro (eq|mem)
    · have := (small_cost k).2 eq.symm;omega
    · have := ih.2 mem;omega

end RCompress.Brotli.Run

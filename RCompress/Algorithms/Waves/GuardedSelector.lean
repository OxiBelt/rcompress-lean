import RCompress.Algorithms.Waves.GuardedEdges
import RCompress.Algorithms.Waves.FilteredTable

namespace RCompress.LZ.Wave.Joint.Gate
variable {σ τ : Type} (g : Tariff σ τ) (allow : Token → Bool)
  (a : Graph) (w cap : Nat)

/-- The selector has to simulate only edges which can issue a coding offer. -/
structure Picker where
  edges : Nat → List Token
  valid : ∀ i t, t ∈ edges i → a.Allowed i t ∧ fits cap t ∧ allow t
  covers : ∀ i t, a.Allowed i t → fits cap t → allow t →
    ∃ u ∈ edges i, Replaces (g.restrict allow) w cap u t

def full : Picker g allow a w cap where
  edges i := (admitted a cap i).filter allow
  valid i t hit := by
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hit
    exact ⟨(admitted_iff.mp mem).1,(admitted_iff.mp mem).2,ok⟩
  covers i t legal room ok :=
    ⟨t,List.mem_filter.mpr ⟨admitted_iff.mpr ⟨legal,room⟩,ok⟩,.refl ..⟩

section
variable {g allow a w cap}

theorem congruent {t u : Token} (left : allow t) (right : allow u) :
    Replaces (g.restrict allow) w cap t u ↔ Replaces g w cap t u := by
  have same : Simulates (g.restrict allow) t u ↔ Simulates g t u := by
    simp [Simulates,Tariff.restrict,left,right]
  exact ⟨fun h => ⟨h.size,same.mp h.code,h.schedule⟩,
    fun h => ⟨h.size,same.mpr h.code,h.schedule⟩⟩

def prune (test : Test g) (allow : Token → Bool) (a : Graph) (w cap : Nat) :
    Picker g allow a w cap where
  edges i := (test.order w cap).prune ((admitted a cap i).filter allow)
  valid i t hit := (full g allow a w cap).valid i t
    (((test.order w cap).basic _).valid t hit)
  covers i t live fit ok := by
    have facts := (test.order w cap).basic ((admitted a cap i).filter allow)
    obtain ⟨u,hit,le⟩ := facts.covers t (List.mem_filter.mpr ⟨admitted_iff.mpr ⟨live,fit⟩,ok⟩)
    have yes := (List.mem_filter.mp (facts.valid _ hit)).2
    exact ⟨u,hit,(congruent yes ok).mpr (Test.Related.replaces le)⟩

end

namespace Picker
variable {g allow a w cap} (sel : Picker g allow a w cap)

/-- Proof device. Missing, disallowed edges can simulate themselves. -/
def restore : Selector (g.restrict allow) a w cap where
  edges i := sel.edges i ++ (admitted a cap i).filter fun t => !(allow t)
  allowed i t hit := by
    rcases List.mem_append.mp hit with good|bad
    · obtain ⟨live,room,_⟩ := sel.valid _ _ good
      exact ⟨live,room⟩
    · exact admitted_iff.mp (List.mem_filter.mp bad).1
  covers i t live room := by
    by_cases ok : allow t
    · obtain ⟨u,good,le⟩ := sel.covers i t live room ok
      exact ⟨u,List.mem_append.mpr (.inl good),le⟩
    · exact ⟨t,List.mem_append.mpr (.inr (List.mem_filter.mpr
        ⟨admitted_iff.mpr ⟨live,room⟩,by simp [ok]⟩)),.refl ..⟩

def expand (i : Nat) (read : Lookup σ τ) :=
  (sel.edges i).flatMap (proposals g w cap i read)

theorem expansion (i : Nat) (read : Lookup σ τ) :
    sel.restore.expand i read = sel.expand i read := by
  unfold Selector.expand restore expand
  dsimp only
  rw [List.flatMap_append,untouched g allow w cap i read
    (fun t (m : t ∈ sel.edges i) => (sel.valid i t m).2.2),absent,List.append_nil]
  intro t m
  simpa using (List.mem_filter.mp m).2

end Picker
end RCompress.LZ.Wave.Joint.Gate

import RCompress.Cost.ReadProof

namespace RCompress.LZ.Cuts

def cycle (h : Bytes) := h ++ periodic h 10 10

def exactOne {α : Type} (f : Bytes → α) := ∃ (i : Nat) (g : α → α),
  ∀ h : Bytes, h.length = 15 → g (lookup f h i) = f (cycle h)

theorem lowerCycle {α : Type} [DecidableEq α] {f : Bytes → α} {h : Bytes} {w : Missing → Bytes}
    (test : ∀ m, localTest f h (w m) m)
    (a : f (cycle h) ≠ f (cycle (w .before)))
    (b : f (cycle h) ≠ f (cycle (w .after))) : ¬exactOne f := by
  rintro ⟨i,g,corr⟩
  have e (m : Missing) (different : zone i ≠ m) : f (cycle h) = f (cycle (w m)) := by
    rw [← corr h (test m).1,← corr _ (test m).2.1,same (test m) i different]
  by_cases first : zone i = .before
  · exact b (e _ (by simp [first]))
  · exact a (e _ first)

theorem crcPair : ¬exactOne check := lowerCycle crcWitness (by decide +kernel) (by decide +kernel)
theorem adlerPair : ¬exactOne sum := lowerCycle adlerWitness (by decide +kernel) (by decide +kernel)

theorem upperCycle {α : Type} {f : Bytes → α} {ops : Updates α} (law : Preserves ops f) :
    ∃ result : α → α → α, ∀ h : Bytes, h.length = 15 →
      result (lookup f h 5) (lookup f h 15) = f (cycle h) := by
  refine ⟨fun p s => ops.copy 10 10 p s p,fun h len => ?_⟩
  have ok := periodic_spec (h := h) (d := 10) (n := 10) (by decide) (by omega)
  have e := law.interval ok (Nat.le_refl _)
  rw [List.take_length,periodic_length,len] at e
  have full : lookup f h 15 = f h := by rw [lookup,← len,List.take_length]
  rw [full];exact e

theorem twoCRC :
    ∃ result : CRC.Word → CRC.Word → CRC.Word, ∀ h : Bytes, h.length = 15 →
      result (lookup check h 5) (lookup check h 15) = check (cycle h) :=
  upperCycle (CRC.shortPreserves CRC.init)

theorem twoAdler :
    ∃ result : Adler.Pair → Adler.Pair → Adler.Pair, ∀ h : Bytes, h.length = 15 →
      result (lookup sum h 5) (lookup sum h 15) = sum (cycle h) :=
  upperCycle (Adler.verified false)

end RCompress.LZ.Cuts

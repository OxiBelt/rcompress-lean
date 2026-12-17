import RCompress.Formats.Brotli.Segmentation.LegalStates

namespace RCompress.Brotli.Segment

/-- The consumer knows the mode, the fixed chunk length and the
    incoming counter. It can inspect the chunk only via the message. -/
def Reports (op : Rewrite) (n : Nat) {m : Nat}
    (save : Bytes → Fin m) (finish : Fin m → Nat → Nat) :=
  ∀ xs : Bytes, xs.length = n → ∀ i < width op, finish (save xs) i = ending op i xs

theorem reports (op : Rewrite) (n : Nat) :
    Reports op n (record op) (fun code i => digit (width op) code.val i) :=
  fun xs _ i lt => readRecord op xs i lt

theorem minStates {op : Rewrite} {n m : Nat} {save : Bytes → Fin m}
    {finish : Fin m → Nat → Nat} (ok : Reports op n save finish) :
    (states (width op) n).length ≤ m := by
  let codes := (List.finRange m).map fun q => encode (width op) (finish q) (width op)
  have subset : states (width op) n ⊆ codes := by
    intro c h
    obtain ⟨xs,size,rfl⟩ := (classify ..).mp h
    exact List.mem_map.mpr ⟨save xs,List.mem_finRange _,same (ok xs size)⟩
  simpa [codes,states] using (noDuplicates _ _).length_le_of_subset subset

theorem minBits {op : Rewrite} {n b : Nat} {save : Bytes → Fin (2^b)}
    {finish : Fin (2^b) → Nat → Nat} (enough : limitAt op ≤ n)
    (ok : Reports op n save finish) : bits op ≤ b := by
  have card := minStates ok
  rw [size op n enough] at card
  have lo : 2^(bits op-1) < fixedSize op := by
    cases op <;> simp [bits,fixedSize]
  by_cases short : b < bits op
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ bits op-1)
    omega
  omega

theorem incoming (op : Rewrite) {q : Nat} (lo : q < width op) :
    ending op 0 [leader q] = q := by simp [ending,trace,step,inverse op lo]

theorem contextual {op : Rewrite} {n m : Nat} {save : Bytes → Fin m}
    {finish : Fin m → UInt8 → Nat}
    (observes : ∀ xs : Bytes, xs.length = n → ∀ x, finish (save xs) x = ending op 0 (x::xs)) :
    (states (width op) n).length ≤ m := by
  apply minStates (save := save) (finish := fun s q => finish s (leader q))
  intro xs len q lo
  dsimp only
  rw [observes xs len]
  simp [ending,trace,step,inverse op lo]

end RCompress.Brotli.Segment

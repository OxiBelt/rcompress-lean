import RCompress.Formats.Brotli.Segmentation.PairedClosure

namespace RCompress.Brotli.Segment

namespace Joint

/-- Both modes must be available from the same message. The queries
    can arrive after the original bytes have been discarded. -/
def Reports (n : Nat) {m : Nat} (save : Bytes → Fin m)
    (load : Fin m → Rewrite → Nat → Nat) :=
  ∀ xs : Bytes, xs.length = n → ∀ op, ∀ q < width op,
    load (save xs) op q = ending op q xs

def bits13 (xs : Bytes) : Fin (2^13) :=
  ⟨paired xs,Nat.lt_trans (size (admissible xs)) (by decide)⟩

theorem lossless (n : Nat) :
    Reports n bits13 (fun i => observe i.val) := fun xs _ op _ h => read xs op h

theorem needed {n m : Nat} {save : Bytes → Fin m} {load : Fin m → Rewrite → Nat → Nat}
    (right : Reports n save load) : (target n).length ≤ m := by
  let values := (List.finRange m).map fun a => recover (load a)
  have sub : target n ⊆ values := by
    intro v h
    obtain ⟨xs,len,rfl⟩ := (solution ..).mp h
    exact List.mem_map.mpr ⟨save xs,List.mem_finRange _,contract (right xs len)⟩
  have nodup : (target n).Nodup := noDuplicates _ _
  simpa [values] using nodup.length_le_of_subset sub

theorem exactDemand {n m : Nat} {save : Bytes → Fin m} {load : Fin m → Rewrite → UInt8 → Nat}
    (right : ∀ xs : Bytes, xs.length = n → ∀ op x, load (save xs) op x = ending op 0 (x::xs)) :
    (target n).length ≤ m := by
  apply needed (save := save) (load := fun v op q => load v op (leader q))
  intro xs h op q lt
  dsimp only
  rw [right xs h]
  simp [ending,trace,Segment.step,inverse op lt]

theorem longSize {n : Nat} (long : 16 ≤ n) : 4096 < (target n).length := by
  by_cases high : 25 ≤ n
  · rw [constant high];decide
  have all : ∀ i : Fin 25, 16 ≤ i.val → 4096 < byLength[i.val]?.getD 0 := by decide +kernel
  rw [atLength (by omega)]
  exact all ⟨n,by omega⟩ long

theorem thirteen {n b : Nat} {save : Bytes → Fin (2^b)}
    {load : Fin (2^b) → Rewrite → Nat → Nat} (long : 16 ≤ n)
    (ok : Reports n save load) : 13 ≤ b := by
  have bound := needed ok
  have size := longSize long
  by_cases short : b ≤ 12
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) short
    omega
  omega

theorem allDemand {m : Nat} {save : Bytes → Fin m} {load : Fin m → Rewrite → Nat → Nat}
    (ok : ∀ n, Reports n save load) : 5256 ≤ m := by
  let codes := (List.finRange m).map (fun q => recover (load q))
  have sub : union 18 ⊆ codes := by
    intro c mem
    obtain ⟨xs,rfl⟩ := (existsByteWord c).mp mem
    exact List.mem_map.mpr ⟨_,List.mem_finRange _,contract (ok _ xs rfl)⟩
  have clean : (union 18).Nodup := noDuplicates _ _
  have le := clean.length_le_of_subset sub
  rw [cycleCount.1] at le
  simpa [codes] using le

end Joint

end RCompress.Brotli.Segment

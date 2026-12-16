import RCompress.Formats.Deflate.Coupled.NibbleBody

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

variable {a : Window} {xs : Bytes}

theorem legal (ok : Within a xs) :
    Stream .complete 32768 [] xs (encode a xs) := by
  rw [equal ok]
  exact Learned.Model.stream (ready ok) (literals Deflate.limits [] xs)

def result (k : Nat) (xs rest : Bytes) : Option (Bytes × Bytes) :=
  if xs.length ≤ k then some (xs,rest) else none

theorem readEq (ok : Within a xs) (k : Nat) (rest : Bytes) :
    readStream .complete 32768 [] k (encode a xs++rest) = result k xs rest := by
  have known (j : Nat) (bound : xs.length ≤ j) :
      readStream .complete 32768 [] j (encode a xs++rest) = some (xs,rest) :=
    stream_iff.mpr ⟨bound,_,legal ok,rfl⟩
  unfold result
  split
  next le => exact known k le
  next small =>
    cases run : readStream .complete 32768 [] k (encode a xs++rest) with
    | none => rfl
    | some pair =>
      obtain ⟨ys,more⟩ := pair
      obtain ⟨bound,wire⟩ := stream_iff.mp run
      have again : readStream .complete 32768 [] xs.length (encode a xs++rest) =
          some (ys,more) := stream_iff.mpr ⟨by omega,wire⟩
      rw [known _ (Nat.le_refl _)] at again
      cases again
      omega

theorem inflateEq (ok : Within a xs) (k : Nat) (rest : Bytes) :
    inflate k (encode a xs++rest) = if xs.length ≤ k ∧ rest = [] then some xs else none := by
  rw [inflate,readEq ok,result]
  split <;> simp [*]

theorem bestSingle {x : UInt8} (region : compact a) (hit : contains a x) :
    Single x (model a) (encode a [x]) 96 ∧ (encode a [x]).length = 12 ∧
    ∀ b v m, Single x b v m → (encode a [x]).length ≤ v.length := by
  have h : Within a [x] := by simpa [Within] using hit
  have cost := (span a).2.2.mpr region
  have len : (encode a [x]).length = 12 := by simp [sizeExact,cost]
  have live := support.mp (ready h)
  have bits : (model a).bitCount [.lit x] = 96 := by
    change ((model a).lead true ++ (model a).payload ([x].map Token.lit)).length = _
    rw [List.length_append,leadLen,cost,payload h,payloadSize]
    rfl
  refine ⟨?_,len,?_⟩
  · rw [equal h,← bits]
    exact Coupled.realize live
  intro b v m valid
  obtain ⟨on,eq,size⟩ := unique valid
  have := (minimum on).1
  omega

end RCompress.Deflate.Coupled.Nibble

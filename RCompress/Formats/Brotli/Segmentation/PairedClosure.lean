import RCompress.Formats.Brotli.Segmentation.BothSaturated

namespace RCompress.Brotli.Segment

namespace Joint

def observe (c : Nat) : Rewrite → Nat → Nat
  | .shift _ => digit 4 (c/27)
  | .ferment => digit 3 (c%27)

theorem read (xs : Bytes) (op : Rewrite) {q : Nat} (h : q < width op) :
    observe (paired xs) op q = ending op q xs := by
  cases op with
  | ferment => rw [observe,right];exact endState h xs
  | shift p => rw [observe,left xs p];exact endState h xs

def recover (answer : Rewrite → Nat → Nat) :=
  join (encode 4 (answer (.shift 0)) 4) (encode 3 (answer .ferment) 3)

theorem contract {xs : Bytes} {answer : Rewrite → Nat → Nat}
    (ok : ∀ op, ∀ i < width op, answer op i = ending op i xs) : recover answer = paired xs := by
  rw [recover,split xs 0]
  have a : encode 4 (answer (.shift 0)) 4 = summary (.shift 0) xs := same (ok _)
  have b : encode 3 (answer .ferment) 3 = summary .ferment xs := same (ok _)
  rw [a,b]

theorem distinguish (xs ys : Bytes) :
    paired xs = paired ys ↔ ∀ op, ∀ q < width op, ending op q xs = ending op q ys := by
  constructor
  · intro eq op q h
    rw [← read xs op h,eq,read ys op h]
  · intro h
    have a := contract (xs := xs) (answer := fun op q => ending op q xs)
      (fun _ _ _ => rfl)
    exact a.symm.trans (contract h)

theorem existsByteWord (c : Nat) : c ∈ union 18 ↔ ∃ xs, paired xs = c := by
  constructor
  · rw [allLengths]
    rintro ⟨_,_,xs,_,h⟩;exact ⟨_,h⟩
  · rintro ⟨xs,rfl⟩
    rw [union,← closed (xs.length+18) (by omega),← union,allLengths]
    exact ⟨xs.length,by omega,xs,rfl,rfl⟩

theorem cycleCount : (union 18).length = 5256 ∧
    (target 25).length = 4997 ∧ (target 16).length = 4264 ∧
    (target 15).length = 4060 := by
  rw [saturated (by decide),constant (by decide),atLength (by decide),atLength (by decide)]
  decide

end Joint

end RCompress.Brotli.Segment

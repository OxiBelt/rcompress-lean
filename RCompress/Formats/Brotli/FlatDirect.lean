import RCompress.Cost.FlatMinimum
import RCompress.Formats.Brotli.BoundComplex

namespace RCompress.Brotli.Run.FlatCost
open Wire PrefixCode Collapse

/-- A fixed menu for every complete flat main alphabet. At depth
    eight the initial anchor supplies the first positive width. -/
def packed (d : Nat) : Bits :=
  if d ≤ 3 then
    low 2 (if d = 3 then 2 else 0) ++ fields [1,1] ++
      List.replicate (2^d) (decide (d = 2))
  else if d ≤ 6 then
    let es := ((clOrder.drop 3).take 6).map (fun i => if i = d ∨ i = 16 then 1 else 0)
    low 2 3 ++ fields es ++ [false] ++ (digits 4 (2^d-1)).flatMap (fun x => true :: low 2 x)
  else if d = 8 then
    low 2 3 ++ fields [3,3,3,3,0,1] ++ (digits 4 256).flatMap (fun x => false :: low 2 x)
  else directHeader d

def body (limit : Nat) : Grammar (List Nat) := do
  let skip ← Grammar.field 2
  if skip = 1 then Grammar.reject else
    let aux ← lengthCode skip
    lengths aux {} 32768 limit

variable {d limit : Nat} {xs : Bits}

theorem form (pos : 0 < d) (hi : d ≤ 15) :
    (packed d).length = optimum d ∧ (packed d).take 2 ≠ low 2 1 := by
  have all : ∀ i : Fin 16, 0 < i.val →
      (packed i.val).length = optimum i.val ∧ (packed i.val).take 2 ≠ low 2 1 := by decide +kernel
  exact all ⟨d,Nat.lt_succ_of_le hi⟩ pos

theorem assembly (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ limit)
    (input : (body (2^d)).run xs = some (flat d,[])) :
    (prefixCode limit).accepts (.regular (directAlphabet d pos)) xs := by
  rw [body,Grammar.run_bind] at input
  obtain ⟨⟨s,ys⟩,mode,rest⟩ := Option.bind_eq_some_iff.mp input
  dsimp only at rest
  split at rest
  · contradiction
  next notSimple =>
    rw [Grammar.run_bind] at rest
    obtain ⟨⟨a,z⟩,header,got⟩ := Option.bind_eq_some_iff.mp rest
    have large := Bounded.resized got (show (flat d).length ≤ limit by simpa [flat] using room)
    apply accept_of_run
    simp only [prefixCode,Grammar.run_bind,mode,Option.bind_some,notSimple,↓reduceIte,complex,
      header,large,Grammar.requireSome,actual pos hi,Grammar.run_pure]

theorem achieved (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ limit) :
    (prefixCode limit).accepts (.regular (directAlphabet d pos)) (packed d) := by
  by_cases special : d ≤ 6 ∨ d = 8
  · have all : ∀ i : Fin 9, 0 < i.val → (i.val ≤ 6 ∨ i.val = 8) →
        (body (2^i.val)).run (packed i.val) = some (flat i.val,[]) := by decide +kernel
    exact assembly pos hi room (all ⟨d,by omega⟩ pos special)
  · have seen := direct_read pos hi room []
    rw [List.append_nil] at seen
    rw [packed,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact accept_of_run seen

end RCompress.Brotli.Run.FlatCost

import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode

variable {a : Alphabet} {xs : List Nat} {v : Option Nat} {w n : Nat} {bs : Bits}

theorem gain (run : RunSpec a v w n bs) :
    n ≤ 6*bs.length + 90*(bs.length/8) ∧
      (0 < w → 1 < n → n-1 ≤ 6*(bs.length-2)+90*((bs.length-2)/8)) := by
  cases run with
  | direct _ code =>
    have := a.progress (a.encoding.mp code).1
    obtain ⟨_,rfl⟩ := a.encoding.mp code
    omega
  | same _ code num | small code num | large code num =>
    have := a.progress (a.encoding.mp code).1
    obtain ⟨_,rfl⟩ := a.encoding.mp code
    obtain ⟨_,rfl⟩ := field_iff.mp num
    rw [List.length_append,low_length];omega

theorem paid (path : Widths a v xs bs) {i : Nat} (nonzero : 0 < width xs i)
    (after : i+1 < xs.length) : 2 ≤ bs.length ∧ i ≤ 6*(bs.length-2)+90*((bs.length-2)/8) := by
  induction path generalizing i with
  | done => simp at after
  | @step prev val cnt ys code tail run more ih =>
    obtain ⟨all,pos⟩ := gain run
    obtain ⟨u,uv,_,len,r⟩ := run.fields
    have cn := a.progress uv.1
    have min : 1 ≤ code.length := by rw [r,Run.bits,List.length_append];omega
    have extent : (List.replicate cnt val).length = cnt := List.length_replicate
    rw [List.length_append,extent] at after
    rw [List.length_append]
    rw [width] at nonzero
    by_cases lt : i < cnt
    · rw [List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left lt,
        Option.getD_some] at nonzero
      by_cases long : 1 < cnt
      · have := pos nonzero long;omega
      have := more.cost_bound;omega
    · rw [List.getElem?_append_right (by omega),extent] at nonzero
      have := ih (i := i-cnt) nonzero (by omega);omega

theorem declared {m : Metadata} (path : Widths m.alphabet v xs bs)
    (prior : ∀ x, v = some x → 0 < x → x < 16 ∧ m.alphabet.active x)
    (x : Nat) (mem : x ∈ xs) (live : 0 < x) : x < 16 ∧ m.alphabet.active x := by
  induction path with
  | done => contradiction
  | @step old w cnt _ _ _ run _ ih =>
    have step : 0 < w → w < 16 ∧ m.alphabet.active w := by
      intro h
      cases run with
      | direct lt code => exact ⟨lt,(m.alphabet.encoding.mp code).1⟩
      | same eq _ _ => exact prior _ eq h
      | small | large => omega
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp left
      exact step live
    · exact ih (by intro y eq;cases eq;exact step) right

end RCompress.Deflate.Dynamic

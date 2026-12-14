import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Dynamic.Island
open Wire PrefixCode

variable {a : Alphabet} {xs : List Nat} {prev : Option Nat} {w n i : Nat} {bs : Bits}

theorem capacity (one : RunSpec a prev w n bs) :
    2*n ≤ 5*bs.length + 236*(bs.length/8) ∧
      (0 < w → n ≤ 6 ∧ 2*n ≤ 5*bs.length ∧ 0 < bs.length) := by
  cases one with
  | direct _ code =>
    have := a.progress (a.encoding.mp code).1
    obtain ⟨_,rfl⟩ := a.encoding.mp code;omega
  | same _ code extra | small code extra | large code extra =>
    have := a.progress (a.encoding.mp code).1
    obtain ⟨_,rfl⟩ := a.encoding.mp code
    obtain ⟨_,rfl⟩ := field_iff.mp extra
    rw [List.length_append,low_length];omega

theorem floorSum (u v : Nat) : u/8+v/8 ≤ (u+v)/8 := by omega

theorem length (walk : Widths a prev xs bs) :
    2*xs.length ≤ 5*bs.length + 236*(bs.length/8) := by
  induction walk with
  | done => simp
  | @step _ _ _ _ code tail one _ ih =>
    have := floorSum code.length tail.length
    have := (capacity one).1
    rw [List.length_append,List.length_replicate,List.length_append];omega

theorem ending (walk : Widths a prev xs bs) (live : 0 < width xs i) :
    0 < bs.length ∧ 2*(i+1) ≤ 5*bs.length + 236*((bs.length-1)/8) := by
  induction walk generalizing i with
  | done => simp [width] at live
  | @step v val cnt ys code tail run rest ih =>
    have len : (List.replicate cnt val).length = cnt := List.length_replicate
    rw [width] at live
    rw [List.length_append]
    by_cases lt : i < cnt
    · rw [List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left lt,
        Option.getD_some] at live
      have := (capacity run).2 live;omega
    · rw [List.getElem?_append_right (by omega),len] at live
      have suffix := ih (i := i-cnt) live
      have sum := floorSum code.length (tail.length-1)
      rw [show code.length+(tail.length-1) = code.length+tail.length-1 by omega] at sum
      have := (capacity run).1;omega

theorem locate (walk : Widths a prev xs bs) (live : 0 < width xs i) :
    ∃ pre first v n code ys tail,
      Widths a prev pre first ∧ RunSpec a v (width xs i) n code ∧
      Widths a (some (width xs i)) ys tail ∧
      pre.length ≤ i ∧ i < pre.length+n ∧
      xs = pre ++ List.replicate n (width xs i) ++ ys ∧ bs = first++code++tail := by
  induction walk generalizing i with
  | done => simp [width] at live
  | @step v val cnt ys code tail run rest ih =>
    have len : (List.replicate cnt val).length = cnt := List.length_replicate
    by_cases lt : i < cnt
    · have eq : width (List.replicate cnt val++ys) i = val := by
        rw [width,List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left lt]
        rfl
      rw [eq]
      exact ⟨[],[],_,_,_,_,_,.done _,run,rest,Nat.zero_le _,by simpa,rfl,rfl⟩
    · have eq : width (List.replicate cnt val++ys) i = width ys (i-cnt) := by
        rw [width,List.getElem?_append_right (by omega),len];rfl
      rw [eq] at live ⊢
      obtain ⟨pre,first,u,k,b,zs,suffix,p,f,t,p1,p2,p3,p4⟩ := ih live
      refine ⟨_,_,_,_,_,_,_,.step run p,f,t,?_,?_,?_,?_⟩
      · rw [List.length_append,len];omega
      · rw [List.length_append,len];omega
      · simpa only [List.append_assoc] using congrArg (List.replicate cnt val ++ ·) p3
      · simpa only [List.append_assoc] using congrArg (code ++ ·) p4

end RCompress.Deflate.Dynamic.Island

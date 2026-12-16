import RCompress.Formats.Deflate.Coupled.DetailedCensus

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

variable {p i j k : Nat} {s : Totals} {xs : List Nat}

theorem cut (cover : Cover p xs s k) (hit : 0 < width xs i) :
    ∃ a b, a+b = s.longs ∧ i-138*a + (xs.length-i-1-138*b) + 1 ≤ quota s k := by
  induction cover generalizing i with
  | nil => simp [width] at hit
  | @step p w n t l ys u m hd tail ih =>
    rw [width] at hit
    rw [List.length_append,List.length_replicate]
    by_cases low : i < n
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt low,
        Option.getD_some] at hit
      obtain ⟨_,_,cap,pure,_⟩ := hd
      have only := pure hit
      have rem := tail.count.2
      refine ⟨0,u.longs,?_⟩
      simp only [quota,Totals.plus] at cap rem ⊢
      omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt low),
      List.length_replicate] at hit
    obtain ⟨a,b,eq,le⟩ := ih (i := i-n) hit
    have cap := hd.2.2.1
    refine ⟨t.longs+a,b,?_⟩
    simp only [quota,Totals.plus] at le cap ⊢
    omega

theorem cuts (cover : Cover p xs s k) (one : 0 < width xs i) (two : 0 < width xs j)
    (lt : i < j) :
    ∃ a b c, a+b+c = s.longs ∧
      i-138*a + (j-i-1-138*b) + (xs.length-j-1-138*c) + 2 ≤ quota s k := by
  induction cover generalizing i j with
  | nil => simp [width] at one
  | @step p w n t l ys u m hd tail ih =>
    rw [width] at one two
    rw [List.length_append,List.length_replicate]
    obtain ⟨_,_,cap,pure,_⟩ := hd
    by_cases low : i < n
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt low,
        Option.getD_some] at one
      have only := pure one
      by_cases early : j < n
      · have rem := tail.count.2
        refine ⟨0,0,u.longs,?_⟩
        simp only [quota,Totals.plus] at cap rem ⊢
        omega
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt early),
        List.length_replicate] at two
      obtain ⟨b,c,eq,le⟩ := cut tail (i := j-n) two
      refine ⟨0,b,c,?_⟩
      simp only [quota,Totals.plus] at cap le ⊢
      omega
    have late : n ≤ j := by omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt low),
      List.length_replicate] at one
    rw [List.getElem?_append_right (by simpa),List.length_replicate] at two
    obtain ⟨a,b,c,eq,le⟩ := ih (i := i-n) (j := j-n) one two (by omega)
    refine ⟨t.longs+a,b,c,?_⟩
    simp only [quota,Totals.plus] at cap le ⊢
    omega

theorem lastZero (cover : Cover p xs s k) (positive : 0 < p) (len : xs.length = 1)
    (zero : width xs 0 = 0) : k < s.zeros := by
  cases cover with
  | nil => contradiction
  | @step _ w n t l ys u m hd tail =>
    have g := tail.count.1
    have pos := hd.1
    rw [List.length_append,List.length_replicate] at len
    rw [width,List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt pos,
      Option.getD_some] at zero
    have := hd.2.2.2.2.2 positive zero (by omega)
    simp only [Totals.plus]
    omega

theorem terminal (cover : Cover p xs s k) (positive : 0 < width xs i)
    (zero : width xs (i+1) = 0) (len : xs.length = i+2) : k < s.zeros := by
  induction cover generalizing i with
  | nil => simp at len
  | @step p w n t l ys u m hd tail ih =>
    rw [width] at positive zero
    rw [List.length_append,List.length_replicate] at len
    simp only [Totals.plus]
    have head := hd.2.1
    by_cases low : i < n
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt low,
        Option.getD_some] at positive
      by_cases inside : i+1 < n
      · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt inside,
          Option.getD_some] at zero
        omega
      rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
        show i+1-n = 0 by omega] at zero
      have := lastZero tail positive (by omega) zero
      omega
    rw [List.getElem?_append_right (by simp;omega),List.length_replicate] at positive zero
    rw [show i+1-n = i-n+1 by omega] at zero
    have := ih (i := i-n) positive zero (by omega)
    omega

end RCompress.Deflate.Coupled.Band

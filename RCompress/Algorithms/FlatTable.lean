import RCompress.Spec.SingleShape

namespace RCompress.Brotli.Run.Collapse
open Wire PrefixCode

theorem sameAlphabet {a b : Alphabet} (active : ∀ i, a.active i ↔ b.active i)
    (code : ∀ i, a.word i = b.word i) : a = b := by
  have same : a.shape = b.shape := by
    funext i bits
    exact propext (by rw [a.encoding,b.encoding,active,code])
  have cursor : a.parse = b.parse := by
    funext xs
    apply Option.ext
    rintro ⟨i,rest⟩
    rw [a.parse_iff,b.parse_iff,active,code]
  have support : a.active = b.active := funext (fun i => propext (active i))
  have equal := funext code
  cases a
  cases b
  rw [Alphabet.mk.injEq]
  exact ⟨same,support,equal,cursor⟩

def directAlphabet (d : Nat) (pos : 0 < d) : Alphabet where
  shape := Prefix d
  active := (· < 2^d)
  word := fun i => if i < 2^d then high d i else []
  parse := readHigh d
  encoding := by
    intro x bits
    rw [prefix_iff]
    by_cases h : x < 2^d <;> simp [h]
  reading := readHigh_exact _
  progress := by
    intro x live
    simp [live,pos]

variable {d : Nat}

theorem filled (pos : 0 < d) (low : d ≤ 15) :
    Fits (flat d) 15 ∧ used (flat d) 15 = 32768 := by
  have bound (w) (m : w ∈ flat d) : w ≤ 15 := by
    rw [List.eq_of_mem_replicate m];exact low
  have full : used (flat d) 15 = 32768 := by
    rw [← mass_eq bound,mass,flat,List.map_replicate,List.sum_replicate_nat,flat_mass pos low]
  exact ⟨⟨Nat.le_of_eq full,bound⟩,full⟩

theorem actual (pos : 0 < d) (low : d ≤ 15) :
    complete 15 (flat d) = some (.regular (directAlphabet d pos)) := by
  obtain ⟨fit,ok⟩ := filled pos low
  rw [complete,dite_eq_left fit,ite_eq_left (show used (flat d) 15 = 2^15 from ok)]
  congr 2
  apply sameAlphabet
  · intro i
    change 0 < width (flat d) i ↔ i < 2^d
    by_cases hit : i < 2^d <;> simp [width,flat,hit,pos]
  · intro i
    change word .shorterFirst (flat d) i = if i < 2^d then high d i else []
    by_cases hit : i < 2^d
    · have full : used (flat d) d = 2^d := by
        have bound : ∀ w ∈ flat d, w ≤ d := by
          intro w m;rw [List.eq_of_mem_replicate m];exact Nat.le_refl _
        rw [← mass_eq bound,mass,flat,List.map_replicate,List.sum_replicate_nat]
        simp [cost,Nat.ne_of_gt pos]
      have current : width (flat d) i = d := by simp [width,flat,hit]
      rw [word,current,ite_eq_left hit]
      simp only [numeral,base,full]
      simp [flat,List.take_replicate,Nat.min_eq_left (Nat.le_of_lt hit)]
    · have absent : width (flat d) i = 0 := by simp [width,flat,hit]
      rw [word,absent,ite_eq_right hit];rfl

end RCompress.Brotli.Run.Collapse

import RCompress.Formats.Deflate.Coupled.TwoDirect

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire Describe RCompress.Deflate.Learned

variable {b : Model} {x : UInt8}

theorem decomposition (live : Carries b x) (optimal : usedBits b x = 2)
    (separate : x.toNat < 255) :
    ∃ m : Metadata, ∃ ls ms,
      Plan (Describe.prices m) none (List.replicate x.toNat 0) ls ∧
      Plan (Describe.prices m) (some 1) (List.replicate (255-x.toNat) 0) ms ∧
      0 < Describe.prices m 1 ∧
      68 + cost (Describe.prices m) ls + cost (Describe.prices m) ms +
        2*Describe.prices m 1 + 1 ≤ b.fields.length := by
  obtain ⟨book,fields,head⟩ := b
  let b : Model := ⟨book,fields,head⟩
  have vector : book.literals = pairVector x.toNat book.literals.length :=
    pair_form (b := b) live optimal
  have endCode : PrefixCode.width book.literals 256 = 1 :=
    ((pair (b := b) live).2.mp optimal).2
  cases head with
  | @trees m pre code desc ll dd path legal =>
    obtain ⟨valid,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at valid
    have limit := fieldRequirements (b := book) (by omega) (by omega) path legal
    have min : 18 ≤ m.fields.length := by omega
    have budget : 68 ≤ m.bits.length := by rw [meta_size];omega
    obtain ⟨rs,ok,eq⟩ := Describe.decode (correspond m) path
    have charge : code.length = cost (Describe.prices m) rs := by
      rw [eq];exact (ok.encode (correspond m)).2
    rw [vector,pairVector] at ok
    simp only [List.append_assoc,List.singleton_append] at ok
    obtain ⟨ls,ms,tailRs,left,mid,rest,active,amount⟩ :=
      Coupled.split (by omega : 0 < 255-x.toNat) ok
    have more := Coupled.tail rest (by
      change 1 ≤ (List.replicate (book.literals.length - 257) 0 ++ book.distances).length
      rw [List.length_append];omega)
    refine ⟨m,ls,ms,left,mid,active,?_⟩
    change _ ≤ (m.bits++code).length
    rw [List.length_append,charge]
    omega

def shortIndex (i : Nat) := i = 0 ∨ i = 255 ∨ (117 ≤ i ∧ i ≤ 138)
instance (i : Nat) : Decidable (shortIndex i) := by unfold shortIndex;infer_instance

theorem must (live : Carries b x) (lowest : b.bitCount [.lit x] = 92) :
    shortIndex x.toNat := by
  have bound := (minimum live).2 lowest
  have max := x.toNat_lt
  by_cases endAt : x.toNat = 255
  · exact .inr (.inl endAt)
  obtain ⟨m,left,right,lo,hi,on,fee⟩ :=
    decomposition live bound.2 (by omega)
  have fixed := exactly_two lo hi (by omega) (by omega)
  unfold shortIndex
  omega

theorem isolated (live : Carries b 253) (opt : usedBits b 253 = 2) :
    98 ≤ b.bitCount [.lit 253] := by
  obtain ⟨m,ls,ms,left,mid,on,price⟩ := decomposition live opt (by decide)
  change Plan (Describe.prices m) none (List.replicate 253 0) ls at left
  change Plan (Describe.prices m) (some 1) (List.replicate 2 0) ms at mid
  obtain ⟨zero,eq⟩ := two_direct mid
  rw [charged,opt]
  by_cases long : 25 ≤ cost (Describe.prices m) ls
  · omega
  obtain ⟨big,low⟩ := mark_price left (by rw [List.length_replicate];decide) (by omega)
  have one := unit_pair m.safe (by decide) zero on big (by decide) (by decide) (by decide)
  have two := unit_pair m.safe (by decide) big zero on (by decide) (by decide) (by decide)
  have three := unit_pair m.safe (by decide) big on zero (by decide) (by decide) (by decide)
  unfold Describe.prices at *
  omega

theorem global253 (live : Carries b 253) : 93 ≤ b.bitCount [.lit 253] := by
  have h := minimum live
  have no : ¬shortIndex (253 : UInt8).toNat := by decide
  exact Nat.lt_of_le_of_ne h.1 (fun eq => no (must live eq.symm))

end RCompress.Deflate.Coupled

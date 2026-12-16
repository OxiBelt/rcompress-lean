import RCompress.Formats.Deflate.Coupled.ShortPositions

namespace RCompress.Deflate.Coupled
open LZ Wire RCompress.Deflate.Dynamic RCompress.Deflate.Learned

def wider : Model := ⟨Short.b .four,Short.header .four,Short.header_spec .four⟩

theorem run {x : UInt8} {d k : Nat} (valid : 257-k ≤ x.toNat) :
    PrefixCode.width (List.replicate (257-k) 0 ++ List.replicate k d) x.toNat = d := by
  have lt := x.toNat_lt
  rw [PrefixCode.width,List.getElem?_append_right (by simpa using valid),
    List.length_replicate,List.getElem?_replicate_of_lt (by omega),Option.getD_some]

theorem tall_price {x : UInt8} (hi : 249 ≤ x.toNat) :
    Carries taller x ∧ taller.bitCount [.lit x] = 93 := by
  have lit : PrefixCode.width taller.books.literals x.toNat = 3 :=
    run (d := 3) (k := 8) hi
  have ending : PrefixCode.width taller.books.literals 256 = 3 := by decide +kernel
  have overhead : taller.fields.length = 84 := (Short.size .three).1
  rw [Carries,charged,usedBits,overhead,lit,ending]
  decide

theorem wide_price {x : UInt8} (hi : 241 ≤ x.toNat) :
    Carries wider x ∧ wider.bitCount [.lit x] = 94 := by
  have lit : PrefixCode.width wider.books.literals x.toNat = 4 :=
    run (d := 4) (k := 16) hi
  have ending : PrefixCode.width wider.books.literals 256 = 4 := by decide +kernel
  have overhead : wider.fields.length = 83 := (Short.size .four).1
  rw [Carries,charged,usedBits,overhead,lit,ending]
  decide

theorem atLeast93 {x : UInt8} (no : ¬shortIndex x.toNat)
    {b : Model} {v : Bytes} {m : Nat} (valid : Single x b v m) : 93 ≤ m := by
  obtain ⟨live,rfl,_⟩ := unique valid
  exact Nat.lt_of_le_of_ne (minimum live).1 (fun eq => no (must live eq.symm))

theorem exact93 {x : UInt8} (lo : 249 ≤ x.toNat) (hi : x.toNat < 255) : Best x 93 := by
  obtain ⟨active,price⟩ := tall_price lo
  refine ⟨⟨_,_,price ▸ realize active⟩,?_⟩
  exact fun _ _ _ ok => atLeast93 (by unfold shortIndex;omega) ok

theorem byte_optimal {x : UInt8} (lo : 241 ≤ x.toNat) :
    (wider.raw [.lit x]).length = 12 ∧
      ∀ b v m, Single x b v m → (wider.raw [.lit x]).length ≤ v.length := by
  obtain ⟨active,price⟩ := wide_price lo
  have len := (unique (realize active)).2.2
  rw [price] at len
  refine ⟨len,?_⟩
  intro b v m ok
  obtain ⟨live,eq,size⟩ := unique ok
  have floor := (minimum live).1
  omega

end RCompress.Deflate.Coupled

import RCompress.Formats.Deflate.Coupled.TwoLeaves
import RCompress.Formats.Deflate.Learned.LearnedFrontier

namespace RCompress.Deflate.Coupled
open LZ Wire PrefixCode RCompress.Deflate.Dynamic RCompress.Deflate.Learned

def usedBits (b : Model) (x : UInt8) :=
  width b.books.literals x.toNat + width b.books.literals 256

def Carries (b : Model) (x : UInt8) := 0 < width b.books.literals x.toNat

theorem support {b : Model} {x : UInt8} : b.Supported [.lit x] ↔ Carries b x := by
  constructor
  · intro ok
    exact ok.2 _ List.mem_cons_self
  · intro yes
    exact ⟨b.end_present,fun t hit => by obtain rfl := List.mem_singleton.mp hit;exact yes⟩

theorem charged (b : Model) (x : UInt8) :
    b.bitCount [.lit x] = 3+b.fields.length + usedBits b x := by
  rw [Model.bits,Model.payload,Deflate.body,Deflate.body,Deflate.emit,Deflate.emit,
    List.length_append,Reprice.literal_size,Reprice.literal_size]
  rfl

theorem pair {b : Model} {x : UInt8} (ok : Carries b x) :
    2 ≤ usedBits b x ∧
    (usedBits b x = 2 ↔ width b.books.literals x.toNat = 1 ∧ width b.books.literals 256 = 1) := by
  have endCode : 0 < width b.books.literals 256 := b.end_present
  unfold Carries at ok
  unfold usedBits
  omega

theorem low {b : Books} {m : Metadata} {code : Bits} {x : UInt8}
    (path : Widths m.alphabet none (b.literals++b.distances) code)
    (live : 0 < width b.literals x.toNat) :
    10-m.fields.length/2 ≤ width b.literals x.toNat := by
  have member : width b.literals x.toNat ∈ b.literals := by
    rw [PrefixCode.width,List.getElem?_eq_getElem (width_pos live)]
    exact List.getElem_mem ..
  exact Floor.height path _ (List.mem_append_left _ member) live

theorem prices {b : Books} {bs : Bits} (ok : HeaderSpec .complete b bs)
    {x : UInt8} (on : 0 < width b.literals x.toNat) :
    87 ≤ bs.length ∨ 90 ≤ bs.length+width b.literals x.toNat+width b.literals 256 := by
  have prior := ok.complete_minimum.2.1
  rw [Reprice.literal_size] at prior
  cases ok with
  | @trees m head code desc ll dd path legal =>
    obtain ⟨valid,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at valid
    have lit := low path on
    have stop := fieldRequirements (b := b) (by omega) (by omega) path legal
    have early : 0 < width (b.literals++b.distances) x.toNat := by
      rw [PrefixCode.width,List.getElem?_append_left (width_pos on)];exact on
    have last : 0 < width (b.literals++b.distances) 256 := by
      rw [PrefixCode.width,List.getElem?_append_left (show 256 < b.literals.length by omega)]
      exact legal.1
    have min := initial path early last x.toNat_lt (by decide) (by rw [List.length_append];omega)
    have endCode := legal.1
    rw [List.length_append,meta_size] at prior ⊢
    by_cases long : 18 ≤ m.fields.length
    · omega
    by_cases small : m.fields.length ≤ 15
    · omega
    by_cases size : 50 ≤ code.length
    · omega
    have floor := Floor.threshold path legal (by omega) (by omega) (by omega) (by omega)
    rw [show 10-m.fields.length/2 = 2 by omega] at floor
    change 24 ≤ code.length at floor
    omega

theorem minimum {b : Model} {x : UInt8} (live : Carries b x) :
    92 ≤ b.bitCount [.lit x] ∧
    (b.bitCount [.lit x] = 92 → b.fields.length = 87 ∧ usedBits b x = 2) := by
  have bound := prices b.valid live
  have charge := (pair live).1
  rw [charged]
  unfold usedBits at *
  omega

end RCompress.Deflate.Coupled

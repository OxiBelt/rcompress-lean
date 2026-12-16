import RCompress.Formats.Zstd.Huffman.Pairs.MarkerPositions

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def jumpMatches (n : Nat) (get : Nat → UInt8) :=
  (List.range 6).all (fun i => get i == atList (jump n) i)

def checkFour (n len : Nat) (get : Nat → UInt8) :=
  decide (6 ≤ n ∧ width n < 65536 ∧ len = fourSize n) && jumpMatches n get && flags n get

def probeFour (n : Nat) (raw : Array UInt8) :=
  checkFour n raw.size (fun i => raw[i]?.getD 0)

theorem jumpMatches_iff {raw : Bytes} {n : Nat} (enough : 6 ≤ raw.length) :
    jumpMatches n (atList raw) ↔ raw.take 6 = jump n := by
  simp only [jumpMatches,List.all_eq_true,List.mem_range,beq_iff_eq,atList]
  have size := jump_length n
  constructor
  · intro agree
    apply List.ext_getElem
    · rw [List.length_take,size];omega
    intro i h k
    have lit := agree i (by omega)
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem k,
      Option.getD_some,Option.getD_some] at lit
    rw [List.getElem_take]
    exact lit
  · intro eq i le
    rw [← eq,List.getElem?_take,ite_eq_left le]

theorem check_iff (n : Nat) (raw : Bytes) :
    checkFour n raw.length (atList raw) ↔ layout n raw ∧ flags n (atList raw) := by
  simp only [checkFour,Bool.and_eq_true,decide_eq_true_eq,layout]
  have enough : raw.length = fourSize n → 6 ≤ raw.length := by unfold fourSize;omega
  constructor
  · rintro ⟨⟨⟨low,high,s⟩,eq⟩,flags⟩
    exact ⟨⟨low,high,s,(jumpMatches_iff (enough s)).mp eq⟩,flags⟩
  · rintro ⟨⟨low,high,s,eq⟩,flags⟩
    exact ⟨⟨⟨low,high,s⟩,(jumpMatches_iff (enough s)).mpr eq⟩,flags⟩

theorem proven (a : Origin) (n : Nat) (raw : Bytes) :
    (readFour (book a).alphabet n raw).isSome = checkFour n raw.length (atList raw) := by
  by_cases ok : layout n raw
  · obtain ⟨u,v,s,t,p⟩ := partition ok
    rw [validParts a p ok.1 ok.2.1,← offsets p]
    apply Bool.eq_iff_iff.mpr
    rw [check_iff]
    simp [ok]
  · have miss : readFour (book a).alphabet n raw = none := by rw [← decodeFour_eq,
        decodeFour,ite_eq_right ok]
    have no := mt (check_iff n raw).mp (fun h => ok h.1)
    simp [miss,no]

theorem validate (a : Origin) (n : Nat) (raw : Array UInt8) :
    (readFour (book a).alphabet n raw.toList).isSome = probeFour n raw := by
  rw [proven,probeFour,Array.length_toList]
  have f : atList raw.toList = fun i => raw[i]?.getD 0 := by
    funext i;rw [atList,Array.getElem?_toList]
  rw [f]

end RCompress.Zstd.Huffman.Pairs

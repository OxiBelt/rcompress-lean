import RCompress.Formats.Zstd.OpeningScan

namespace RCompress.Zstd.Incremental
open Wire

abbrev BlockState := Scanner.Both Octets Nat (Scanner.Pocket 131072)

def blockData (w word : Nat) : Scanner (Scanner.Pocket 131072) Block :=
  let kind := word/2%4
  let n := word/8
  let m := Block.extent kind n
  if h : kind < 3 ∧ n ≤ blockLimit w ∧ m ≤ blockLimit w then
    let bound : m ≤ 131072 := Nat.le_trans h.2.2 (Nat.min_le_right ..)
    (Scanner.pocket m bound).filterMap fun bytes =>
      some ⟨decide (word%2 = 1),kind,n,bytes⟩
  else Scanner.stop none

def block (w : Nat) : Scanner BlockState Block := (number 3).bind (blockData w)
def trailer := number 4

theorem block_active (w : Nat) : ∃ s, (block w).start = .need s := ⟨_,rfl⟩
theorem trailer_active : ∃ s, trailer.start = .need s := ⟨_,rfl⟩

theorem block_eq (w : Nat) : (block w).read = Block.read w := by
  funext xs
  rw [block,Scanner.read_bind,number_eq (by decide),Block.read]
  cases readLittle 3 xs with
  | none => rfl
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,blockData]
    split
    next yes =>
      rw [Scanner.filter_eq,Scanner.pocket_eq]
      simp
    next no => rw [Scanner.read_stop];rfl

theorem trailer_eq : trailer.read = readLittle 4 := number_eq (by decide)

theorem trailer_iff {n : Nat} {xs rest : Bytes} :
    trailer.read xs = some (n,rest) ↔ ∃ tr, Trailer true (some n) tr ∧ xs = tr++rest := by
  rw [trailer_eq,← Zstd.trailer_iff,readTrailer,ite_eq_left rfl]
  simp [Option.map_eq_some_iff,Prod.exists]

end RCompress.Zstd.Incremental

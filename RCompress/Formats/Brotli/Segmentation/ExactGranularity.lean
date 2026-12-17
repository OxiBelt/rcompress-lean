import RCompress.Formats.Brotli.Segmentation.PairedLowerBound

namespace RCompress.Brotli.Segment

namespace Joint

def minimumBits (n : Nat) :=
  if n < 16 then ([0,3,5,7,8,9,10,11,11,12,12,12,12,12,12,12] : List Nat)[n]?.getD 13 else 13

theorem sharp (n : Nat) :
    (target n).length ≤ 2^minimumBits n ∧
    (0 < minimumBits n → 2^(minimumBits n-1) < (target n).length) := by
  by_cases high : 25 ≤ n
  · rw [constant high,minimumBits,ite_eq_right (by omega)]
    decide
  have all : ∀ k : Fin 25, (byLength[k.val]?.getD 0) ≤ 2^minimumBits k.val ∧
      (0 < minimumBits k.val → 2^(minimumBits k.val-1) < byLength[k.val]?.getD 0) := by
    decide +kernel
  rw [atLength (by omega)]
  exact all ⟨n,by omega⟩

def index (book : List Nat) (b val : Nat) : Fin (2^b) :=
  let i := book.idxOf val
  ⟨i%2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def fetch {b : Nat} (book : List Nat) (i : Fin (2^b)) := book[i.val]?.getD 0

theorem recoverIndex {xs : List Nat} {b x : Nat} (small : xs.length ≤ 2^b) (mem : x ∈ xs) :
    fetch xs (index xs b x) = x := by
  have cap := List.idxOf_lt_length_of_mem mem
  simp only [fetch,index,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le cap small),
    List.getElem?_eq_getElem cap,Option.getD_some,List.getElem_idxOf]

theorem enough (n : Nat) :
    Reports n (fun xs => index (target n) (minimumBits n) (paired xs))
      (fun c => observe (fetch (target n) c)) := by
  intro xs len op q lt
  dsimp only
  have hit := (solution n _).mpr ⟨xs,len,rfl⟩
  rw [recoverIndex (sharp n).1 hit]
  exact read xs op lt

theorem necessary {n b : Nat} {save : Bytes → Fin (2^b)}
    {load : Fin (2^b) → Rewrite → Nat → Nat} (ok : Reports n save load) :
    minimumBits n ≤ b := by
  apply Nat.le_of_not_gt
  intro short
  have lo := (sharp n).2 (by omega)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ minimumBits n-1)
  have high := needed ok
  omega

end Joint

end RCompress.Brotli.Segment

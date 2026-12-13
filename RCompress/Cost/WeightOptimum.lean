import RCompress.Algorithms.WeightChoice

namespace RCompress.Zstd.FSE.Sparse
open Huffman Wire PrefixCode

variable {ws lengths : List Nat} {depth : Nat} {xs : Bytes}

theorem two {t : Table} {i j : Nat} {bs : Bits} (ok : Dual t i j bs ws) :
    2 ≤ ws.length := by
  cases ok with
  | final => simp
  | next _ tail => exact Nat.succ_le_succ tail.nonempty

theorem multipleInputs {t : Table} (ok : DuoPayload t ws xs) : 2 ≤ ws.length := by
  obtain ⟨_,_,_,_,_,_,_,_,dual,_⟩ := ok
  exact two dual

/-- Wire optimum over direct nibbles and the full class of positive dyadic
    counts, negative unit counts and zeros. Every valid initial-state pair,
    count spelling, gap grouping and padding in the modeled grammar competes. -/
theorem optimal (precise : Bool) (ok : Complete ws lengths depth) (other : Rival ws xs) :
    (send precise ws).length ≤ xs.length + if precise then 0 else 1 := by
  have live := (Dyadic.mass_limit ok).1
  rw [(sound precise ok).2]
  cases other with
  | @direct n tag packed lo head len =>
    obtain ⟨limit,rfl⟩ := leField_iff.mp head
    have size : ((nibbles packed).take (n-127)).length ≤ 128 := by
      rw [List.length_take];omega
    have le := (noMore (precise := precise) (direct_mem.mpr size)).2
    rw [Plan.price,List.length_take] at le
    rw [List.length_append,little_length]
    omega
  | @compressed n d tag head body ps keys _ lead _ header power data =>
    have fit : 5 ≤ d ∧ d ≤ 6 := ⟨header.valid.1,header.valid.2.2.1⟩
    have nonempty := multipleInputs data
    obtain ⟨ks,rfl,valid⟩ := admissible header power data
    have low := payloadLower valid live header data
    obtain ⟨a,trained,price⟩ := train_optimum precise valid
    have le := (noMore (coded_mem.mpr ⟨nonempty,fit,trained⟩)).2
    rw [Plan.price] at le
    rw [List.length_append,(leField_iff.mp lead).2,little_length]
    omega

theorem sandwich (ok : Complete ws lengths depth) :
    (send true ws).length ≤ (send false ws).length ∧
    (send false ws).length ≤ (send true ws).length + 1 :=
  ⟨optimal true ok (sound false ok).1,optimal false ok (sound true ok).1⟩

theorem comparison (precise : Bool) (ok : Complete ws lengths depth) :
    (send precise ws).length ≤ (Dyadic.send ws).length + if precise then 0 else 1 := by
  have live := (Dyadic.mass_limit ok).1
  have direct (short : ws.length ≤ 128) :=
    (noMore (precise := precise) (direct_mem.mpr short)).2
  rw [(sound precise ok).2,(Dyadic.send_spec ok).2.1,Dyadic.budget]
  by_cases tiny : ws.length ≤ 1
  · rw [ite_eq_left tiny]
    have le := direct (by omega)
    rw [Plan.price] at le;omega
  obtain ⟨a,trained,price⟩ := train_optimum precise (fallback ws (Dyadic.bestWire ws).1)
  have le := (noMore (coded_mem.mpr ⟨by omega,⟨by decide,by decide⟩,trained⟩)).2
  rw [Plan.price] at le
  rw [encodedPrice (Dyadic.bestWire ws).1 live] at price
  rw [ite_eq_right tiny]
  by_cases short : ws.length ≤ 128
  · rw [ite_eq_left short]
    have best := direct short
    rw [Plan.price] at best;omega
  rw [ite_eq_right short];omega

theorem readback (precise : Bool) (ok : Complete ws lengths depth) (suffix : Bytes) :
    readWeights (send precise ws ++ suffix) = some (ws,suffix) :=
  (sound precise ok).1.valid.read _

end RCompress.Zstd.FSE.Sparse

import RCompress.Algorithms.AliasPadded
import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Variant.Dual
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def direct (b : Books) :=
  (directMeta b).bits ++ directBits (directMeta b).alphabet (b.literals++b.distances)

variable {ts : List Token} {b : Books} {head bits : Bits}

theorem four (b : Books) {i : Nat} (small : i < 16) :
    ((directMeta b).alphabet.word i).length = 4 := by
  have sizes : ∀ i ∈ List.range 16, width (scatter directFields) i = 4 := by decide +kernel
  exact (book_size .shorterFirst (scatter directFields) i).trans (sizes i (List.mem_range.mpr small))

theorem cost_direct (b : Books) :
    (direct b).length = 71 + 4*(b.literals.length+b.distances.length) := by
  have cap : ∀ i ∈ b.literals++b.distances, i ≤ 15 :=
    fun i mem => (List.mem_append.mp mem).elim (b.left.2 i) (b.right.2 i)
  have amount (ws : List Nat) (limit : ∀ i ∈ ws, i ≤ 15) :
      (directBits (directMeta b).alphabet ws).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons i is ih =>
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp limit
      rw [directBits,List.flatMap_cons,List.length_append,four b (by omega)]
      rw [directBits] at ih
      rw [ih rest,List.length_cons];omega
  rw [direct,List.length_append,amount _ cap,List.length_append,Describe.size_meta]
  have len : (directMeta b).fields.length = 19 := rfl
  rw [len]

theorem header_ceiling (cnt : CountsOK b) (law : Legal .complete b.literals b.distances) :
    (code b).length ≤ 71 + 4*(b.literals.length+b.distances.length) := by
  have safe : ∀ i ∈ b.literals++b.distances, i < 16 ∧ (directMeta b).alphabet.active i := by
    intro i mem
    have h := (List.mem_append.mp mem).elim (b.left.2 i) (b.right.2 i)
    exact ⟨by omega,direct_active b (by omega)⟩
  have spec : HeaderSpec .complete b (direct b) :=
    .trees (meta_encoding.mpr ⟨direct_metadata .complete cnt,rfl⟩) rfl rfl
      (direct_spec _ _ safe) law
  rw [← cost_direct]
  exact code_best cnt law spec

theorem trained_ceiling (ts : List Token) :
    (code (Training.train ts)).length ≤ 1335 := by
  apply Nat.le_trans (header_ceiling (Training.counts ts) (Training.legal ts))
  rw [(Training.sizes ts).1,(Training.sizes ts).2]
  have := Training.ll_limits ts
  have := Training.dd_limits ts
  omega

theorem comparison (head : Bits)
    (input : Events b.ll b.dd ts bits) :
    (winner ts).length + head.length ≤
      (close head bits).length + (code (Learn.book (Learn.mode ts) ts)).length := by
  have events := Learn.safe (Repair.fallback input) (Learn.mode ts)
  have small := best (fee ts (Learn.mode ts)) events
  have lower : (Learn.data (Learn.mode ts) ts).length ≤ bits.length := Learn.optimal input
  simp only [close,List.length_cons,List.length_append] at small ⊢
  omega

theorem excess (ok : HeaderSpec .complete b head) (input : Events b.ll b.dd ts bits) :
    (winner ts).length ≤ (close head bits).length + 1252 ∧
      (encode ts).length ≤ (pack (close head bits)).length + 157 := by
  have upper := comparison head input
  have low := ok.complete_minimum.1
  have high : (code (Learn.book (Learn.mode ts) ts)).length ≤ 1335 := trained_ceiling _
  rw [size (Repair.fallback input),bytes,pack_length,pack_length]
  omega

end RCompress.Deflate.Variant.Dual

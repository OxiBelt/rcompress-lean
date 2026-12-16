import RCompress.Formats.Zstd.Reverse.CommandWitness
import RCompress.Formats.Zstd.Reverse.ChoiceSize

namespace RCompress.Zstd.Backward.Floor
open LZ Wave RCompress.Zstd.Quotient Search

def limit (b field : Nat) := (8*b-(8*(field+1)+5))/13

def capacity (b : Nat) :=
  max (min 127 (limit b 1)) (max (min 32511 (limit b 2)) (limit b 3))

theorem fits {k b : Nat} (pos : 0 < k) :
    leastBytes k ≤ b ↔ k ≤ capacity b := by
  unfold leastBytes amount capacity limit
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem step (n : Nat) : leastBytes n < leastBytes (n+1) := by
  unfold leastBytes amount
  repeat' first | omega | split

variable {ts : List Token} {v : Bytes} {vs : List Nat} {r t : Repeats}

theorem bound (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072) :
    (Literals.store (Group.pool ts)).length + leastBytes (Joined.count ts) ≤
      (serialize ts vs).length := by
  have use := (recover_path ok).1
  have src : Expands Group.limits [] (tokens (fill ts vs)) v := by rw [tokens_fill];exact legal
  have run := projection src use .rfc [] small
  have low := lower run small
  rw [count,tagged,tokens_fill,(recover_path ok).2] at low
  rw [serialize,List.length_append]
  exact Nat.add_le_add_left low _

def room (n literals : Nat) := capacity (n-literals-1)

theorem permitted (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072)
    (low : (serialize ts vs).length < (selectBlock true v).payload.length) :
    Joined.count ts ≤ room v.length (Literals.store (Group.pool ts)).length := by
  by_cases pos : 0 < Joined.count ts
  · apply (fits pos).mp
    have floor := bound legal ok small
    have raw := select_no_larger true v
    rw [Block.length] at raw
    omega
  · omega

end RCompress.Zstd.Backward.Floor

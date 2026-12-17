import RCompress.Formats.Brotli.Snapshots.Order.RewardBound

namespace RCompress.Brotli.Snapshots.OrderDP

def packed : Codec UInt32 :=
  ⟨fun v => UInt32.ofNat (v.label + 16*v.total),
   fun w => ⟨w.toNat/16,w.toNat%16⟩⟩

theorem recover {v : Link} (fits : v.total < 2^28) (label : v.label < 16) :
    packed.get (packed.put v) = v := by
  have low : v.label+16*v.total < 2^32 := by omega
  simp only [packed,UInt32.toNat_ofNat',Nat.mod_eq_of_lt low,Nat.add_mul_div_left _ _ (by decide : 0 < 16),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt label,Nat.div_eq_of_lt label,Nat.zero_add]

theorem certified {gain : Reward} {n : Nat} (alphabet : n ≤ 16)
    (reward : Bounded gain n (2^24-1)) : packed.Exact n gain := by
  intro m lt
  have h := smallLink alphabet reward lt
  exact recover h.1 h.2

theorem decodeEq {gain : Reward} {n : Nat} (alphabet : n ≤ 16)
    (reward : Bounded gain n (2^24-1)) :
    packed.optimize n gain = solution n gain :=
  Codec.equivalent (certified alphabet reward)

theorem maximum {gain : Reward} {n : Nat} (alphabet : n ≤ 16)
    (reward : Bounded gain n (2^24-1)) :
    let order := (packed.optimize n gain).rev.reverse
    order.Perm (List.range n) ∧
      ∀ xs, xs.Perm (List.range n) → objective gain xs ≤ objective gain order := by
  obtain ⟨choice,price,win⟩ := Codec.witness (certified alphabet reward)
  exact ⟨choice,fun _ h => by rw [←price];exact win _ h⟩

theorem space (n : Nat) (gain : Reward) :
    4*(packed.tabulate n gain (2^n)).size = 4*2^n := by rw [Codec.size]

theorem wrap :
    packed.get (packed.put ⟨2^28,0⟩) = ⟨0,0⟩ ∧
    packed.get (packed.put ⟨0,16⟩) = ⟨1,0⟩ := by decide +kernel

end RCompress.Brotli.Snapshots.OrderDP

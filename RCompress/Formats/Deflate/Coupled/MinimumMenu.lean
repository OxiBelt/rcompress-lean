import RCompress.Formats.Deflate.Coupled.MenuCapacity

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

def Full (bs : List Model) :=
  ∀ x : UInt8, Region x.toNat → ∃ b ∈ bs, ∃ v k, Single x b v k ∧ v.length ≤ 12

theorem six : Full menu := by
  intro x hit
  have yes := Coupled.realize (selected hit).1
  have len := (unique yes).2.2
  have := (selected hit).2
  exact ⟨_,member x,_,_,yes,by omega⟩

theorem classified {bs : List Model} (full : Full bs) (i : Nat) (hi : i < 256) :
    available bs i ↔ Region i := by
  let x := UInt8.ofNat i
  have eq : x.toNat = i := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt hi]
  rw [← eq,available,List.any_eq_true]
  constructor
  · rintro ⟨b,_,hit⟩
    obtain ⟨v,k,ok,len⟩ := (validUse (x := x)).mp hit
    exact (twelve x).mp ⟨b,v,k,ok,len⟩
  · intro reg
    obtain ⟨b,mem,v,k,ok,len⟩ := full x reg
    exact ⟨b,mem,(validUse (x := x)).mpr ⟨v,k,ok,len⟩⟩

theorem positions {bs : List Model} (full : Full bs) : coverage bs = 80 := by
  have count : (List.range 256).countP (fun i => decide (Region i)) = 80 := by decide +kernel
  rw [coverage,← count]
  exact List.countP_congr (fun i h => by
    rw [decide_eq_true_eq];exact classified full i (List.mem_range.mp h))

theorem minimal : Full menu ∧ menu.length = 6 ∧
    ∀ bs, Full bs → menu.length ≤ bs.length := by
  refine ⟨six,rfl,?_⟩
  intro bs ok
  have := menuBound bs
  rw [positions ok] at this
  change 6 ≤ bs.length
  omega

end RCompress.Deflate.Coupled.Band

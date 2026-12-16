import RCompress.Formats.Zstd.Templates.Schedule.Robust.TransferPrice
import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def probe : State → Bytes
  | none => []
  | some a => spike a

def gate (t : State) : Job := job (probe t)

def offset : State → Nat
  | none => 3
  | some a => 13 + credit (some a)

theorem chargeEmpty (a : Origin) : charge none a = credit (some a) := by
  simp [charge,credit]

theorem lengthSpike (a : Origin) : (spike a).length = 2*credit (some a)+10 := by
  simp [spike,chargeEmpty]

theorem bounded (t : State) : (probe t).length ≤ 38 := by
  cases t with
  | none => decide
  | some a =>
    have cap : credit (some a) ≤ 14 := (costBound (a := a) (s := none)).2
    rw [probe,lengthSpike];omega

theorem notRun (a : Origin) (v : UInt8) (n : Nat) : spike a ≠ List.replicate n v := by
  intro eq
  have inside (x : UInt8) (h : x ∈ spike a) : x = v :=
    (List.mem_replicate.mp (eq ▸ h)).2
  have l := inside (UInt8.ofNat a.val) (by simp [spike])
  have r := inside (UInt8.ofNat (a.val+15)) (by simp [spike])
  have lo : (UInt8.ofNat a.val).toNat = a.val :=
    UInt8.toNat_ofNat_of_lt (show a.val < 256 by omega)
  have hi : (UInt8.ofNat (a.val+15)).toNat = a.val+15 :=
    UInt8.toNat_ofNat_of_lt (show a.val+15 < 256 by omega)
  rw [l] at lo
  rw [r] at hi
  omega

theorem fees (a : Origin) :
    (gate (some a)).plain = offset (some a)+credit (some a) ∧
    (gate (some a)).reuse = offset (some a) ∧
    ∀ b, b ∈ (gate (some a)).allowed ↔ a = b := by
  have lim : (spike a).length < 1024 :=
    Nat.lt_of_le_of_lt (bounded (some a)) (by decide)
  obtain ⟨sz,fee⟩ := (base _).1 lim
  constructor
  · change (selectBlock false (spike a)).bytes.length = _
    rw [selectBlock,ite_eq_right (fun e => notRun a _ _ e.2),Block.length]
    simp only [offset,lengthSpike];omega
  refine ⟨?_,fun b => inRange.trans (extremes a b)⟩
  change reuseCost (spike a).length = _
  rw [reuseCost,fee,sz,lengthSpike,offset]
  omega

theorem emptyPrice : (gate none).plain = 3 := by
  simp [gate,job,probe,selectBlock,Block.length]

theorem gateLower {s t : State} {ms : List Mark} {n : Nat}
    (path : Route s [gate t] ms n) : offset t + due s t ≤ n := by
  cases path with
  | keep r =>
    cases r
    cases t with
    | none => rw [offset,due,emptyPrice];decide
    | some a =>
      rw [(fees a).1,Nat.add_zero]
      exact Nat.add_le_add_left (toll s _) _
  | @use _ _ _ _ _ b hit rest =>
    cases rest
    cases t with
    | none =>
      have cheap : 3 ≤ (gate none).reuse := by decide
      rw [offset,due];omega
    | some a =>
      have := ((fees a).2.2 b).mp hit
      subst b
      rw [(fees a).2.1,Nat.add_zero]
      exact Nat.le_refl _

theorem one (s t : State) : value s [gate t] = offset t + due s t := by
  have opt := optimalAt s [gate t]
  apply Nat.le_antisymm _ (gateLower opt.1)
  cases t with
  | none =>
    have hi := opt.2 _ _ (Route.keep (j := gate none) (.nil s))
    rw [emptyPrice] at hi
    exact hi
  | some a =>
    obtain ⟨_,r,h⟩ := fees a
    have hi := opt.2 _ _ (.use ((h a).mpr rfl) (.nil _))
    rw [r,Nat.add_zero] at hi
    exact hi

end Robust

end RCompress.Zstd.Templates.Schedule

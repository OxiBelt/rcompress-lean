import RCompress.Formats.Shared.Search.Trade.ResidentTables

namespace RCompress.Shared.Search.Trade
open Brotli Share

/-- The reservation is local to one dictionary and base length.
    Different lengths may hold their directories simultaneously. -/
theorem chosen (d : Dictionary) (n : Nat) (targets : List Bytes)
    (cap : Nat) (score : Bill → Nat) (order : respects score) :
    let w := band d n
    let js := jobs d.transforms
    let fee := measure (model w.size n targets) js
    let result := select targets cap score w n js
    (fee result).bits ≤ cap ∧ Bill.Efficient (Valid (model w.size n targets) js) (fee result) ∧
      ∀ other, (fee other).bits ≤ cap → score (fee result) ≤ score (fee other) := by
  let b := band d n
  let js := jobs d.transforms
  let p := (chooseAt b.size n targets js cap score).get (canBuy ..)
  have mem : p ∈ curve b.size n targets js := by
    have eq : chooseAt b.size n targets js cap score = some p := (Option.some_get _).symm
    unfold chooseAt at eq
    exact (List.mem_filter.mp (List.minOn?_mem eq)).1
  obtain ⟨eq,low,win⟩ := selectOptimal b.size n targets js cap score
    (uniqueJobs d.transforms) order
  have best := (fullBank (d := d) (xs := targets) (n := n) p.bill).mp
    (List.mem_map.mpr ⟨p,mem,rfl⟩)
  rw [← eq] at best low win
  exact ⟨low,best,win⟩

def send (targets : List Bytes) (cap : Nat) (score : Bill → Nat)
    (s : Standard) (large : Bool) (raw out : Bytes) : Option Bytes := do
  if 0 < out.length ∧ out.length ≤ 541 then
    let f ← Shared.File.read large raw
    let resident := Frozen.store targets cap score s f
    resident.view.write out
  else none

theorem send_eq (targets : List Bytes) (cap : Nat) (score : Bill → Nat)
    (s : Standard) (large : Bool) (raw out : Bytes) :
    send targets cap score s large raw out =
      Share.write (select targets cap score) s large raw out := by
  rw [send,Share.write,Share.read]
  split
  · cases Shared.File.read large raw <;> simp [Frozen.staged]
  · rfl

theorem sameStream (s : Standard) (large : Bool) (targetsA targetsB : List Bytes)
    (capA capB : Nat) (scoreA scoreB : Bill → Nat) (file target : Bytes) :
    send targetsA capA scoreA s large file target =
      send targetsB capB scoreB s large file target := by
  rw [send_eq,send_eq,sameFile _ fewer,sameFile (select targetsB capB scoreB) fewer]

theorem encoder {s : Standard} {large : Bool} {raw out wire : Bytes}
    {xs : List Bytes} {cap : Nat} {score : Bill → Nat}
    (got : send xs cap score s large raw out = some wire) :
    Length.Admits s large raw out wire ∧
      (∀ v, Length.Admits s large raw out v → wire.length ≤ v.length) ∧
      ∀ k, Shared.decompress s large raw k wire =
        if out.length ≤ k then some out else none := by
  rw [send_eq] at got
  obtain ⟨live,_,cheapest,budget⟩ := Share.correct got
  exact ⟨live,cheapest,budget⟩

end RCompress.Shared.Search.Trade

import RCompress.Experiments.RealConflict
import RCompress.Experiments.RealHistory

namespace RCompress.Shared.Group.Real
open Brotli Common

def competing := [localWire 5000,sample left 4096 4096]

theorem schedules (s : Standard) :
    ∃ b, Group.plan s false (files 4096).put competing = some b ∧
      b.front .concurrent = [0,1024,3072,4096] ∧
      b.front .sequential = [4096] ∧
      (b.front .concurrent).map (price b.clients .concurrent) =
        [9184,10208,12256,16352] ∧
      (b.front .concurrent).map (price b.clients .sequential) =
        [8176,8176,8176,8176] := by
  have x := local_source s 4096 (n := 5000) (by decide) (by decide)
  have y := Realized.single (w := left) (d := 4096) s (by simp [left,Window.Valid])
    (by decide +kernel) 4096
  obtain ⟨b,read,cls,menu⟩ := (x.add y).capture (by decide : 4096 ≤ maxPrefix false)
  refine ⟨b,read,?_⟩
  rw [menu,menu,cls]
  decide +kernel

theorem scheduling_changes_admission (s : Standard) (lanes : Nat) :
    let apply := Group.rewrite s false (files 4096).put competing
    (apply .concurrent lanes 1024).isSome ∧ (apply .sequential lanes 1024).isNone := by
  obtain ⟨b,read,concurrent,sequential,_⟩ := schedules s
  dsimp only
  have first : 1024 ∈ b.front .concurrent := by rw [concurrent];decide
  have other : 1024 ∉ b.front .sequential := by rw [sequential];decide
  obtain ⟨_,ok,_⟩ := emits read first lanes
  simp [Group.rewrite,read,first,other,ok]

end RCompress.Shared.Group.Real

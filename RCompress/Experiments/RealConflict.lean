import RCompress.Experiments.RealList

namespace RCompress.Shared.Group.Real
open Brotli Common

def left := Window.mk 10 false
def right := Window.mk 11 false

def joint (d t : Nat) := [sample left d t,sample right d t]

theorem both (s : Standard) {d : Nat}
    (a : (Sharp.params false).allowed (One.tag (address 10 d)))
    (b : (Sharp.params false).allowed (One.tag (address 11 d))) (t : Nat) :
    Realized s d (joint d t) [client left d t,client right d t] := by
  have x : Realized s d [sample left d t] [client left d t] :=
    Realized.single (w := left) (d := d) s (by simp [left,Window.Valid])
      (by simpa only [left] using a) t
  have y : Realized s d [sample right d t] [client right d t] :=
    Realized.single (w := right) (d := d) s (by simp [right,Window.Valid])
      (by simpa only [right] using b) t
  exact x.add y

theorem endpoint (s : Standard) :
    ∃ b, Group.plan s false (files 2048).put (joint 2048 2048) = some b ∧
      b.front .sequential = [0,2048] ∧ b.front .concurrent = [0,2048] := by
  have pre := both s (d := 2048) (by decide +kernel) (by decide +kernel) 2048
  obtain ⟨b,ok,_,menu⟩ := pre.capture (by decide : 2048 ≤ maxPrefix false)
  refine ⟨b,ok,?_⟩
  rw [menu,menu]
  decide +kernel

theorem cannot_share (s : Standard) :
    ∃ b, Group.plan s false (files 3072).put (joint 3072 3073) = some b ∧
      b.front .sequential = [0] ∧ b.front .concurrent = [0] ∧
      b.clients.map (fun x => optimalCut 3072 [x]) = [3072,2048] := by
  have pre := both s (d := 3072) (by decide +kernel) (by decide +kernel) 3073
  obtain ⟨b,ok,cls,menu⟩ := pre.capture (by decide : 3072 ≤ maxPrefix false)
  refine ⟨b,ok,?_⟩
  rw [menu,menu,cls]
  decide +kernel

end RCompress.Shared.Group.Real

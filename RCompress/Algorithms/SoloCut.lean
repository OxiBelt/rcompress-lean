import RCompress.Spec.ScheduleCut

namespace RCompress.Brotli.Encode.Optimal
open Cache

def resolve (frames : List Frame) (mode : Config) (p : Rates) :=
  match frames with
  | [] => some start
  | [(v,q)] => if v.allowed.enabled 7 then step mode p v q emptyRow 7 else none
  | _ => get (frames.foldl (finish mode p) emptyRow) 7

def quick (pending : Pending) (mode : Config) (p : Rates) :=
  resolve pending.frames mode p

theorem resolve_eq (s : Pending) : s.resolve = quick s := by
  funext mode p
  rw [quick,Pending.resolve]
  cases s.frames with
  | nil => rfl
  | cons pair rest =>
    cases rest with
    | cons => rfl
    | nil =>
      obtain ⟨v,q⟩ := pair
      simp [resolve,get,finish,fill]

@[csimp] theorem staged : Pending.resolve = quick :=
  funext resolve_eq

end RCompress.Brotli.Encode.Optimal

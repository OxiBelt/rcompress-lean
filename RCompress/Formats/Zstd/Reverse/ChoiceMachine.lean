import RCompress.Formats.Zstd.Reverse.ChoiceLedger
import RCompress.Formats.Zstd.Reverse.DemandMinimum
import RCompress.Formats.Zstd.Joint.ResidualSolver

namespace RCompress.Zstd.Backward.Search
open LZ RCompress.Zstd.Joined.Stored.Compact
open RCompress.Zstd.Joined.Stored (payload)

structure State where
  base : Position
  need : Packed
  deriving Repr, DecidableEq, BEq, Inhabited

def place (u : Bool) (i : Nat) (xs : List Tagged) : State :=
  ⟨atRow u i (tokens xs),compile xs⟩

def applyTag (u : Bool) (s : State) (x : Tagged) : State × Nat :=
  let i := s.base.prior-x.1.size
  let price := Backward.move s.base.late x
  let dues := deposit u i x.1 s.base.key
  let next := advance x.1 x.2 s.need
  (⟨⟨i,price.1,dues.1⟩,next⟩,price.2+8*payload u (dl x.1)+dues.2)

def charged (u : Bool) (xs : List Tagged) :=
  (Backward.account xs).2 + 8*payload u (Group.pool (tokens xs)).length + paid u (tokens xs)

theorem base_eq (u : Bool) (s : State) (x : Tagged) :
    (applyTag u s x).1.base = (act u x.1 s.base).1 := by
  obtain ⟨t,v⟩ := x
  simp only [applyTag,act,transfer]

theorem update (u : Bool) (i : Nat) (x : Tagged) (xs : List Tagged) (safe : Sized x.1) :
    let z := applyTag u (place u (i+x.1.size) xs) x
    z.1 = place u i (x::xs) ∧ z.2 + charged u xs = charged u (x::xs) := by
  obtain ⟨t,v⟩ := x
  have step := (RCompress.Zstd.Joined.Stored.Compact.step u safe (tokens xs) i).1
  have fee := (RCompress.Zstd.Joined.Stored.Compact.exact u i safe (tokens xs)).2
  dsimp only at step fee
  refine ⟨?_,?_⟩
  · change State.mk ((applyTag u _ (t,v)).1.base) (advance t v (compile xs)) = _
    rw [base_eq]
    exact congrArg (fun p => State.mk p (advance t v (compile xs))) step
  · have total : payload u ((Group.pool (tokens xs)).length + dl t) =
        payload u (Group.pool (tokens xs)).length + payload u (dl t) := by
      cases u <;> simp [payload]
    have st := identical xs
    simp only [applyTag,place,atRow,Nat.add_sub_cancel,charged,tokens,List.map_cons,
      Backward.account,lit_grows] at *
    simp only [st,total]
    omega

def finish (s : State) := 16 + (s.base.late.resolve 0).2

theorem final (u : Bool) (xs : List Tagged) :
    charged u xs + ((place u 0 xs).base.late.resolve 0).2 = Backward.price u xs := by
  simp only [charged,place,atRow,paid,Backward.price,Backward.finish,identical,
    Joined.Stored.literalPrice,Joined.Stored.terminal]
  omega

end RCompress.Zstd.Backward.Search

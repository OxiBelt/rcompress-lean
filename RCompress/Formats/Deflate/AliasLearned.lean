import RCompress.Algorithms.AliasProfile

namespace RCompress.Deflate.Variant.Learn
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

theorem weights_fit {ws : List Nat} (room : ws.length ≤ 286) : Fits (PM.sparse ws 15) 15 :=
  (PM.sparse_ok (by decide : 0 < 15) (Nat.le_trans (PM.active_bound _)
    (Nat.le_trans room (by decide)))).fits

structure Pair where
  use284 : Bool
  spec : Books

def combine (ts : List Token) (ws : List Nat) (room : ws.length ≤ 286) : Pair :=
  let ord := PM.sparse ws 15
  let dd := learned 15 (Training.ddCount ts) (Training.right ts)
  let df := (Training.train_ok (Training.dd_room ts) (Training.right ts)).fits
  let base : Pair := ⟨false,⟨ord,dd,weights_fit room,df⟩⟩
  let m := PrefixCode.width ws 285
  if m = 0 then base else
    let trial := collapse ws
    let alt := PM.sparse trial 15
    if PM.pathCost trial alt + 5*m < PM.pathCost ws ord then
      ⟨true,⟨alt,dd,weights_fit (by simp only [trial,collapse,List.length_set,List.length_take];omega),df⟩⟩
    else base

def plan (ts : List Token) : Pair :=
  combine ts (weights ts) (by rw [weights,histogram_size];exact (Training.ll_limits ts).2)

def fast (ts : List Token) :=
  let p := plan ts
  wire p.spec p.use284 ts

variable {ts : List Token}

theorem same {ts : List Token} (zero : count258 ts = 0) : sample true ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change mapToken true t::sample true ts = _
    cases t with
    | lit a => rw [mapToken,ih zero]
    | copy d n =>
      rw [count258] at zero
      split at zero
      · contradiction
      next many => simp [mapToken,many,ih zero]

theorem strict_zero (zero : count258 ts = 0) : mode ts = false := by
  rw [← decide_by_charge,select,same zero,zero]
  simp

private theorem agree {a b : Books} (ll : a.literals = b.literals)
    (dd : a.distances = b.distances) : a = b := by
  cases a;cases b;congr

theorem pair_eq (valid : Ready fixedLL fixedD ts) :
    plan ts = ⟨mode ts,book (mode ts) ts⟩ := by
  have dd := distances true ts
  by_cases z : count258 ts = 0
  · rw [strict_zero z,book,identity,plan,combine]
    simp only [final valid,z,↓reduceIte]
    rfl
  have ne : PrefixCode.width (weights ts) 285 ≠ 0 := by rw [final valid];exact z
  rw [plan,combine]
  dsimp only
  rw [ite_eq_right ne]
  split
  next hit =>
    have m : mode ts = true := by rw [← choose_eq valid];exact decide_eq_true hit
    rw [m]
    have eq : PM.sparse (collapse (weights ts)) 15 = (book true ts).literals := by
      rw [collapsed valid];rfl
    congr 1
    exact agree eq dd.symm
  next miss =>
    have m : mode ts = false := by rw [← choose_eq valid];exact decide_eq_false miss
    rw [m,book,identity];rfl

theorem fast_eq (valid : Ready fixedLL fixedD ts) : fast ts = solve ts := by
  rw [fast,pair_eq valid];rfl

end RCompress.Deflate.Variant.Learn

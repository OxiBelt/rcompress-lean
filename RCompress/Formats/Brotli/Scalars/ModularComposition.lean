import RCompress.Formats.Brotli.Scalars.ShiftAction

namespace RCompress.Brotli.Scalars

theorem cancel {x m : Nat} (small : x < m) (a b : Nat) :
    (x+a)%m = (x+b)%m ↔ a%m = b%m := by
  have rest (n : Nat) : ((x+n)%m+(m-x))%m = n%m := by
    rw [Nat.mod_add_mod,show x+n+(m-x) = n+m by omega,Nat.add_mod_right]
  constructor
  · intro h;rw [← rest a,h,rest]
  · intro h;rw [← Nat.add_mod_mod x a m,h,Nat.add_mod_mod]

theorem collision (a b : Nat) (xs : Bytes) :
    move a xs = move b xs ↔ a%modulus xs = b%modulus xs := by
  rw [← faithful,moved,moved,Image.mk.injEq]
  exact ⟨fun h => (cancel (digitRange xs) ..).mp h.2,
    fun h => ⟨rfl,(cancel (digitRange xs) ..).mpr h⟩⟩

theorem unitAct (every : Bool) (ps : List Bytes) : act every 0 ps = ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have id : move 0 = id := funext trivialMove
    cases every <;> simp [act,id]

theorem composeAct (every : Bool) (a b : Nat) (ps : List Bytes) :
    act every b (act every a ps) = act every (a+b) ps := by
  have step : move b ∘ move a = move (a+b) := funext (add a b)
  cases every with
  | false => cases ps <;> simp [act,add]
  | true => rw [mapAll,mapAll,mapAll,List.map_map,step]

theorem identity (every : Bool) (xs : Bytes) : applyShift every 0 xs = xs := by
  rw [applyShift,unitAct,(splitCorrect xs).2]

theorem compose (every : Bool) (a b : Nat) (xs : Bytes) :
    applyShift every b (applyShift every a xs) = applyShift every (a+b) xs := by
  rw [applyShift,repartition,composeAct];rfl

theorem act_eq (every : Bool) (a b : Nat) (xs : Bytes) :
    applyShift every a xs = applyShift every b xs ↔
      act every a (groups xs) = act every b (groups xs) := by
  constructor
  · intro h;rw [← repartition,h,repartition]
  · intro h;rw [applyShift,h];rfl

end RCompress.Brotli.Scalars

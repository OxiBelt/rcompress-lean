import RCompress.Algorithms.BurstLoop

namespace RCompress.Brotli.Encode.Optimal.Burst.Work
open Cache

/-- A candidate query visits one whole spell, one action excluding
    its pending ticket, or one ticket alias including the zero guard. -/
def tickets (m : Config) (r : Recent) (i : Slot) := (aliases m (view r i) r.last).length

def same (r : Recent) := if r.last = r.second then 1 else 0
def third (r : Recent) := if r.last = r.third then 1 else 0
def fourth (r : Recent) := if r.last = r.fourth then 1 else 0
def near (r : Recent) := (around 1 10 r.second r.last).length

def setup (m : Config) (r : Recent) := ((List.finRange 8).map (tickets m r)).sum

theorem numbers (m : Config) (r : Recent) :
    tickets m r 0 = 5 ∧
    tickets m r 1 = 4+same r ∧
    tickets m r 2 = 3+2*same r ∧
    tickets m r 3 = 3+same r+third r ∧
    tickets m r 4 = 2+near r+2*same r ∧
    tickets m r 5 = 2+near r+same r+third r ∧
    tickets m r 6 = 2+near r+2*third r ∧
    tickets m r 7 = 2+near r+third r+fourth r := by
  have length (x y : Nat) : (if x = y then [2] else ([] : List Nat)).length =
      if x = y then 1 else 0 := by split <;> rfl
  have length' (x y : Nat) : (if x = y then [3] else ([] : List Nat)).length =
      if x = y then 1 else 0 := by split <;> rfl
  have v0 : view r 0 = ⟨r.last,r.last,r.last,r.last⟩ := rfl
  have v1 : view r 1 = ⟨r.last,r.last,r.last,r.second⟩ := rfl
  have v2 : view r 2 = ⟨r.last,r.last,r.second,r.second⟩ := rfl
  have v3 : view r 3 = ⟨r.last,r.last,r.second,r.third⟩ := rfl
  have v4 : view r 4 = ⟨r.last,r.second,r.second,r.second⟩ := rfl
  have v5 : view r 5 = ⟨r.last,r.second,r.second,r.third⟩ := rfl
  have v6 : view r 6 = ⟨r.last,r.second,r.third,r.third⟩ := rfl
  have v7 : view r 7 = r := rfl
  have on (a b : Nat) : around a b r.last r.last = [a] := by simp [around]
  simp only [tickets,aliases,v0,v1,v2,v3,v4,v5,v6,v7,aliasCodes,List.length_append,
    List.length_map,length,length',on,List.length_singleton,same,third,fourth,near,↓reduceIte,true_and]
  omega

theorem eight : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide +kernel

theorem total (m : Config) (r : Recent) :
    setup m r = 23 + 7*same r + 5*third r + fourth r + 4*near r := by
  simp only [setup,eight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have h := numbers m r
  omega

theorem hidden (m : Config) (r : Recent) (s : Item) (i : Slot) :
    (options m (view r i) (s.part r.last)).length =
      tickets m r i + (canSkip s.literals s.length).toNat := by
  rw [Item.part,options,copyMenu,Cache.first,beq_self_eq_true,Bool.true_and]
  cases canSkip s.literals s.length <;> simp [tickets,Nat.add_comm]

theorem localSize (s : Item) :
    (menu s).length = 2 + (canSkip s.literals s.length).toNat := by
  rw [menu,holds]
  cases canSkip s.literals s.length <;> rfl

end RCompress.Brotli.Encode.Optimal.Burst.Work

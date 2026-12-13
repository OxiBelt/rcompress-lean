import RCompress.Cost.ByteBudget

namespace RCompress.Wire.Machine

variable {σ α : Type}

def room (limit bits : Nat) := max 1 (min limit ((64-bits)/8))

def amount (limit : Nat) (c : Cursor σ) := room limit c.pending.length

theorem room_pos (limit bits : Nat) : 0 < room limit bits := by unfold room;omega

theorem advances (c : Cursor σ) (limit : Nat) {xs : Bytes} (more : xs ≠ []) :
    (xs.drop (amount limit c)).length < xs.length := by
  have pos := List.length_pos_iff.mpr more
  rw [List.length_drop,amount]
  have := room_pos limit c.pending.length
  omega

variable {m : Machine σ α} {c : Cursor σ}

theorem fits (small : m.Fits) (ok : m.Ready c) (limit : Nat) (xs : Bytes) :
    let extra := xs.take (amount limit c)
    0 < amount limit c ∧ amount limit c ≤ max 1 limit ∧
    (c.pending++unpack extra).length ≤ 64 ∧
    m.steps c.state (c.pending++unpack extra) ≤ 8*extra.length := by
  have spare := pending small ok
  have cost := new_steps ok (unpack (xs.take (amount limit c)))
  rw [unpack_length] at cost
  refine ⟨room_pos ..,by unfold amount room;omega,?_,cost⟩
  simp only [amount,room,List.length_append,unpack_length,List.length_take]
  omega

def loop (m : Machine σ α) (limit : Nat) (c : Cursor σ) (rev : List α)
    (calls : Nat) (xs : Bytes) : Result σ α × Nat :=
  if xs = [] then (.more rev.reverse c,calls)
  else
    let k := amount limit c
    match m.reference c (xs.take k) with
    | .bad => (.bad,calls+1)
    | .done out rest => (.done (rev.reverse++out) (rest++xs.drop k),calls+1)
    | .more out next => m.loop limit next (out.reverse++rev) (calls+1) (xs.drop k)
termination_by xs.length
decreasing_by apply advances;assumption

def bulk (m : Machine σ α) (limit : Nat) (c : Cursor σ) (xs : Bytes) :=
  (m.loop limit c [] 0 xs).1

theorem divided (m : Machine σ α) (c : Cursor σ) (k : Nat) (xs : Bytes) :
    m.reference c xs = (m.reference c (xs.take k)).follow m.reference (xs.drop k) := by
  rw [← resume,List.take_append_drop]

theorem loop_eq (m : Machine σ α) (limit : Nat) (c : Cursor σ) (rev : List α)
    (calls : Nat) (xs : Bytes) (ok : m.Ready c) :
    let run := m.loop limit c rev calls xs
    run.1 = (m.reference c xs).add rev.reverse ∧ calls ≤ run.2 ∧ run.2 ≤ calls+xs.length := by
  rw [loop]
  split
  next nil => subst xs;simp [empty ok,Result.add]
  next live =>
    have short := advances c limit live
    rw [m.divided c (amount limit c) xs]
    dsimp only
    cases hit : m.reference c (xs.take (amount limit c)) with
    | bad | done => exact ⟨rfl,by dsimp;omega,by dsimp;omega⟩
    | more out next =>
      dsimp only
      obtain ⟨eq,low,high⟩ := loop_eq m limit next (out.reverse++rev) (calls+1)
        (xs.drop (amount limit c)) (waiting hit)
      refine ⟨?_,by omega,by omega⟩
      rw [eq,Result.follow,Result.assoc,List.reverse_append,List.reverse_reverse]
termination_by xs.length
decreasing_by apply advances;assumption

theorem bulk_eq (ok : m.Ready c) (limit : Nat) (xs : Bytes) :
    m.bulk limit c xs = m.feed c xs := by
  rw [bulk,(m.loop_eq limit c [] 0 xs ok).1,feed_eq ok,List.reverse_nil,Result.add_nil]

end RCompress.Wire.Machine

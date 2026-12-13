import RCompress.Algorithms.Refill
import RCompress.Core.Reservoir

namespace RCompress.Wire.Machine
variable {σ α : Type}

structure Packed (σ : Type) where
  state : σ
  held : Reservoir

def store (c : Cursor σ) : Packed σ := ⟨c.state,.ofBits c.pending⟩

def Packed.cursor (s : Packed σ) : Cursor σ := ⟨s.state,s.held.bits⟩

def Packed.extend (s : Packed σ) (xs : Bytes) := s.held.join (.ofBits (unpack xs))

def Packed.read (m : Machine σ α) (s : Packed σ) (xs : Bytes) :=
  m.finish (m.drain s.state (s.extend xs).bits)

variable {m : Machine σ α} {c : Cursor σ}

theorem packed_read (m : Machine σ α) (c : Cursor σ) (xs : Bytes) :
    Packed.read m (store c) xs = m.reference c xs := by
  simp [Packed.read,Packed.extend,store,Reservoir.join_bits,reference]

theorem packed_size (ok : m.Ready c) (small : m.Fits) (limit : Nat) (xs : Bytes) :
    let r := (store c).extend (xs.take (amount limit c))
    r.Valid ∧ r.size ≤ 64 ∧ r.data < 2^64 := by
  have le := (fits small ok limit xs).2.2.1
  rw [List.length_append] at le
  have valid := Reservoir.join_valid (Reservoir.ofBits_valid c.pending)
    (Reservoir.ofBits_valid (unpack (xs.take (amount limit c))))
  exact ⟨valid,le,Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide) le)⟩

structure Traffic where
  calls : Nat := 0
  loaded : Nat := 0
  peak : Nat := 0
  deriving Repr, BEq

def Traffic.step (q : Traffic) (bits bytes : Nat) : Traffic :=
  ⟨q.calls+1,q.loaded+bytes,max q.peak (bits+8*bytes)⟩

def measured (m : Machine σ α) (limit : Nat) (s : Packed σ)
    (rev : List α) (q : Traffic) (xs : Bytes) : Result σ α × Traffic :=
  if xs = [] then (.more rev.reverse s.cursor,q)
  else
    let k := room limit s.held.size
    let head := xs.take k
    let tally := q.step s.held.size head.length
    match Packed.read m s head with
    | .bad => (.bad,tally)
    | .done out rest => (.done (rev.reverse++out) (rest++xs.drop k),tally)
    | .more out next => m.measured limit (store next) (out.reverse++rev) tally (xs.drop k)
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have := room_pos limit s.held.size
  have pos : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  omega

theorem measured_eq (m : Machine σ α) (small : m.Fits) (limit : Nat) (c : Cursor σ)
    (rev : List α) (q : Traffic) (xs : Bytes) (ok : m.Ready c) (bound : q.peak ≤ 64) :
    let r := m.measured limit (store c) rev q xs
    (r.1,r.2.calls) = m.loop limit c rev q.calls xs ∧
    r.2.peak ≤ 64 ∧ r.2.loaded ≤ q.loaded+xs.length := by
  rw [measured,loop]
  by_cases nil : xs = []
  · simp [nil,Packed.cursor,store,bound]
  rw [ite_eq_right nil,ite_eq_right nil]
  let amt := amount limit c
  let tally := q.step c.pending.length (xs.take amt).length
  have used := (fits small ok limit xs).2.2.1
  rw [List.length_append,unpack_length] at used
  have space : tally.peak ≤ 64 := Nat.max_le.mpr ⟨bound,used⟩
  have len : tally.loaded + (xs.drop amt).length = q.loaded+xs.length := by
    simp only [tally,Traffic.step,List.length_take,List.length_drop];omega
  have sz : (store c).held.size = c.pending.length := rfl
  dsimp only
  rw [sz,packed_read]
  unfold amount at *
  cases hit : m.reference c (xs.take (room limit c.pending.length)) with
  | bad | done =>
    exact ⟨rfl,space,Nat.le_trans (Nat.le_add_right tally.loaded _) (Nat.le_of_eq len)⟩
  | more out next =>
    obtain ⟨eq,safe,below⟩ := measured_eq m small limit next (out.reverse++rev) tally (xs.drop amt)
      (waiting hit) space
    exact ⟨eq,safe,len ▸ below⟩
termination_by xs.length
decreasing_by exact advances c limit nil

end RCompress.Wire.Machine

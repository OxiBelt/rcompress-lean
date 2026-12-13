import RCompress.Cost.BurstBound

namespace RCompress.Zstd.FSE.Fields
open Wire

/-- Count entries to the two-bit zero-run loop, including the
    terminating group or last failed attempt. -/
def visits (c : FieldCursor) : Nat :=
  match hit : c.read 2 with
  | none => 1
  | some (x,r) => if x < 3 then 1 else visits r + 1
termination_by c.stream.length
decreasing_by exact less hit

structure Tally where
  single : Nat
  full : Nat
  deriving Repr,BEq

def Tally.iterations (t : Tally) := t.single + t.full

def count (c : FieldCursor) : Tally :=
  match more : burst c with
  | some d =>
    let t := count d
    ⟨t.single,t.full+1⟩
  | none =>
    match pair : c.read 2 with
    | none => ⟨1,0⟩
    | some (x,r) =>
      if x < 3 then ⟨1,0⟩
      else
        let t := count r
        ⟨t.single+1,t.full⟩
termination_by c.stream.length
decreasing_by
  · exact faster more
  · exact less pair

variable {c d : FieldCursor}

theorem adds (n : Nat) (same : c.stream = List.replicate (2*n) true ++ d.stream) :
    visits c = visits d+n := by
  induction n generalizing c with
  | zero =>
    have eq := unique (show c.stream = d.stream by simpa using same)
    simp [eq]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),← List.replicate_append_replicate,List.append_assoc] at same
    have read : readLow 2 c.stream = some (3,List.replicate (2*n) true ++ d.stream) :=
      readLow_iff.mpr ⟨by decide,same⟩
    obtain ⟨r,part,rest⟩ := FieldCursor.get read
    rw [visits,part]
    exact congrArg (·+1) (ih rest)

theorem saving (c : FieldCursor) :
    let t := count c
    visits c = t.iterations + 3*t.full := by
  rw [count];split
  next d hit =>
    have h := saving d
    rw [adds 4 (covers hit).1]
    simp only [Tally.iterations] at h ⊢;omega
  next =>
    rw [visits]
    cases got : c.read 2 with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      dsimp only;split
      · rfl
      next =>
        have h := saving r
        simp only [Tally.iterations] at h ⊢;omega
termination_by c.stream.length
decreasing_by
  · rename_i seen;exact faster seen
  · exact less got

theorem blockRun (r : Reservoir) (valid : r.Valid) (short : r.size ≤ 7)
    (full : r.data+1 = 2^r.size) (m : Nat) (xs : Bytes) :
    let all := count ⟨r,List.replicate m 255 ++ xs,valid,short⟩
    let tail := count ⟨r,xs,valid,short⟩
    all = ⟨tail.single,tail.full+m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hit : burst ⟨r,List.replicate m.succ 255 ++ xs,valid,short⟩ =
        some ⟨r,List.replicate m 255 ++ xs,valid,short⟩ := by
      simp [burst,full,List.replicate_succ]
    dsimp only at ih ⊢
    rw [count,hit];simp only [ih];rfl

end RCompress.Zstd.FSE.Fields

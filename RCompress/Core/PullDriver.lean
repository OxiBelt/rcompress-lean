import RCompress.Core.DriverPackets

namespace RCompress.Wire.Driver
variable {S σ : Type}

theorem suffix_lt {p : Driver S σ} {c t : Cursor S σ} {xs out tail : Bytes}
    (ok : p.pull c xs = some (t,out,tail)) (more : tail ≠ []) : tail.length < xs.length := by
  apply (progress_pull ok).1
  intro nil;subst xs;cases ok;contradiction

/-- Semantics of draining every nonempty event before requesting
    a new packet. The pipe forwards chunks separately. -/
def drain (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) : Option (Cursor S σ × Bytes) :=
  match _hit : p.pull c xs with
  | none => none
  | some (t,a,r) =>
    if r = [] then some (t,a)
    else do
      let (u,z) ← drain p t r
      some (u,a++z)
termination_by xs.length
decreasing_by exact suffix_lt _hit (by assumption)

theorem drain_eq (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) :
    p.drain c xs = p.feed c xs := by
  rw [drain,pull_eq p c xs]
  split
  next miss => rw [miss];rfl
  next t a r hit =>
    simp only [hit,Option.bind_eq_bind,Option.bind_some]
    split
    · rfl
    next more => rw [drain_eq p t r]
termination_by xs.length
decreasing_by apply suffix_lt (by assumption) (by assumption)

def chunks (p : Driver S σ) (c : Cursor S σ) : List Bytes → Option Bytes
  | [] => if p.atEnd c then some [] else none
  | x::xs => do
    let (t,a) ← p.drain c x
    let z ← p.chunks t xs
    some (a++z)

theorem chunks_eq (p : Driver S σ) (c : Cursor S σ) (xs : List Bytes) :
    p.chunks c xs = p.packets c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [chunks,packets,drain_eq,packet_eq,ih,Option.pure_def]

end RCompress.Wire.Driver

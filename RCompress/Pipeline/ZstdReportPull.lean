import RCompress.Pipeline.ZstdReportPacket

namespace RCompress.Zstd.Report
open Wire Incremental

def pull (p : Policy) (c : Cursor) : Bytes → Result (Cursor × Bytes × Bytes)
  | [] => .ok (c,[],[])
  | b::bs => do
    let (t,a) ← step p c b
    if a = [] then pull p t bs else .ok (t,a,bs)

theorem pull_eq (p : Policy) (c : Cursor) (xs : Bytes) :
    (pull p c xs).toOption = (machine p).pull c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [pull,bind,step_eq,Driver.pull]
    cases (machine p).step c b with
    | none => rfl
    | some pair =>
      cases pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      split
      · exact ih _
      · rfl

theorem finish_cons (p : Policy) (c : Cursor) (b : UInt8) (xs : Bytes) :
    finish p c (b::xs) = (do
      let (v,a) ← step p c b
      attach a (finish p v xs)) := by
  rw [finish,feed]
  cases step p c b with
  | error => rfl
  | ok pair =>
    obtain ⟨v,a⟩ := pair
    simp only [okBind,finish]
    cases feed p v xs with
    | error => rfl
    | ok next =>
      obtain ⟨t,y⟩ := next
      change close t (a++y) = attach a (close t y)
      rw [close,close];cases eof t <;> rfl

theorem identity (r : Result Bytes) : attach [] r = r := by cases r <;> rfl

theorem event (p : Policy) (c : Cursor) (xs more : Bytes) :
    finish p c (xs++more) = (do
      let (v,a,r) ← pull p c xs
      attach a (finish p v (r++more))) := by
  induction xs generalizing c with
  | nil => exact (identity _).symm
  | cons b bs ih =>
    rw [List.cons_append,finish_cons,pull]
    cases step p c b with
    | error => rfl
    | ok pair =>
      obtain ⟨v,a⟩ := pair
      simp only [okBind]
      split
      next empty => subst a;rw [identity];exact ih _
      next => rfl

theorem irreversible {p : Policy} {c : Cursor} {xs : Bytes} {e : Fault}
    (hit : pull p c xs = .error e) (more : Bytes) : finish p c (xs++more) = .error e := by
  rw [event,hit];rfl

theorem resumes {p : Policy} {c d : Cursor} {xs a r : Bytes}
    (hit : pull p c xs = .ok (d,a,r)) (more : Bytes) :
    finish p c (xs++more) = attach a (finish p d (r++more)) := by
  rw [event,hit];rfl

theorem success {p : Policy} {k : Nat} {parts : List Bytes} {ys : Bytes} :
    file p k parts = .ok ys ↔ Stream p parts.flatten ys ∧ ys.length ≤ k := by
  rw [lifted,exact,decode_iff]

theorem sameError (p : Policy) (k : Nat) {a b : List Bytes} (same : a.flatten = b.flatten) :
    file p k a = file p k b := by
  rw [file,partition,partition,same]

end RCompress.Zstd.Report

import RCompress.Algorithms.TapeEngine

namespace RCompress.LZ.Tape

def run (e : Engine) (p : Limits) (s : Tape) (left : Nat) : List Token → Except Fault (Tape × Nat)
  | [] => .ok (s,left)
  | t::ts =>
    if t.size ≤ left then
      match issue e p s t with
      | none => .error .invalid
      | some u => run e p u (left-t.size) ts
    else .error .outputLimit

def project (s : Tape) : Except Fault (Bytes × State) → Except Fault (Tape × Nat)
  | .ok (out,last) => .ok (s.append out,last.left)
  | .error err => .error err

variable {p : Limits} {s u : Tape} {h xs : Bytes} {e : Engine} {k left : Nat}
  {ts : List Token} {t : Token}

theorem reduced (p : Limits) (h : Bytes) (t : Token) :
    step? p (retain p.window h) t = step? p h t := by
  apply Option.ext
  intro out
  rw [step_iff,step_iff,step_retain]

theorem run_eq (ok : s.Holds p.window h) (e : Engine) (k : Nat) (ts : List Token) :
    run e p s k ts = project s (feed p (LZ.start p h k) ts) := by
  induction ts generalizing s k h with
  | nil => simp [run,feed,project,LZ.start]
  | cons t ts ih =>
    rw [run,issue_eq ok,feed]
    by_cases yes : t.size ≤ k
    · rw [ite_eq_left yes]
      cases hit : step? p h t with
      | none => simp [advance,LZ.start,yes,reduced,hit,chain,project]
      | some out =>
        have prev : advance p (LZ.start p h k) t =
            .ok (out,LZ.start p (h++out) (k-t.size)) := by
          simp [advance,LZ.start,yes,reduced,hit,retain_append]
        rw [prev,chain,Option.map_some]
        dsimp only
        rw [ih (ok.append out)]
        cases feed p (LZ.start p (h++out) (k-t.size)) ts with
        | error => rfl
        | ok res =>
          rcases res with ⟨bs,state⟩
          simp [project,append_append]
    · simp [yes,advance,LZ.start,chain,project]

theorem run_iff (ok : s.Holds p.window h) :
    run e p s k ts = .ok (u,left) ↔
    ∃ out, Expands p h ts out ∧ out.length ≤ k ∧ u = s.append out ∧ left = k-out.length := by
  rw [run_eq ok]
  constructor
  · intro eq
    cases hit : feed p (LZ.start p h k) ts with
    | error => simp [hit,project] at eq
    | ok res =>
      obtain ⟨out,state⟩ := res
      obtain ⟨legal,le,rfl⟩ := feed_iff.mp hit
      rw [hit,project] at eq
      cases eq
      exact ⟨_,legal,le,rfl,rfl⟩
  · rintro ⟨out,legal,le,rfl,rfl⟩
    rw [feed_iff.mpr ⟨legal,le,rfl⟩];rfl

theorem run_space (ok : s.Holds p.window h) (hit : run e p s k ts = .ok (u,left)) :
    u.base = s.base ∧ u.out.size + left = s.out.size + k ∧
    u.out.size ≤ s.out.size + ts.length * max 1 p.maxLength ∧
    u.release.base.cells.size = p.window ∧ u.release.base.used ≤ p.window := by
  obtain ⟨out,legal,le,rfl,rfl⟩ := (run_iff ok).mp hit
  have bound := legal.bound
  have final := (ok.append out).release.space
  rw [out_size]
  exact ⟨rfl,by omega,by omega,final.1,final.2.2⟩

end RCompress.LZ.Tape

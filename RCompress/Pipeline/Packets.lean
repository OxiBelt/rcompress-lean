import RCompress.Pipeline.TapeStream

namespace RCompress.LZ.Tape

structure Session where
  ring : Ring
  left : Nat
  deriving Repr, BEq

def openSession (p : Limits) (h : Bytes) (k : Nat) : Session := ⟨Ring.start p.window h,k⟩

abbrev Result := Except Fault (Bytes × Session)

def send (p : Limits) (s : Session) (e : Engine) (ts : List Token) : Result :=
  match run e p ⟨s.ring,#[]⟩ s.left ts with
  | .error err => .error err
  | .ok (t,k) => .ok (t.out.toList,⟨t.release.base,k⟩)

def observe : Result → Except Fault (Bytes × State)
  | .error err => .error err
  | .ok (out,s) => .ok (out,⟨s.ring.retained,s.left⟩)

def transmit (p : Limits) (s : Session) : List (Engine × List Token) → Result
  | [] => .ok ([],s)
  | (e,ts)::more =>
    match send p s e ts with
    | .error err => .error err
    | .ok (a,next) =>
      match transmit p next more with
      | .error err => .error err
      | .ok (b,final) => .ok (a++b,final)

variable {p : Limits} {h : Bytes} {s : Session} {e : Engine} {ts : List Token}

theorem ready (ok : s.ring.Holds p.window h) : Holds ⟨s.ring,#[]⟩ p.window h :=
  ⟨h,ok,by simp⟩

theorem simulate (ok : s.ring.Holds p.window h) (e : Engine) (ts : List Token) :
    observe (send p s e ts) = feed p (LZ.start p h s.left) ts := by
  rw [send,run_eq (ready ok)]
  cases hit : feed p (LZ.start p h s.left) ts with
  | error => rfl
  | ok res =>
    obtain ⟨out,last⟩ := res
    obtain ⟨_,_,rfl⟩ := feed_iff.mp hit
    have retained := ((ready ok).append out).retain
    simp only [project,observe,LZ.start,out_append,retained,List.nil_append]

theorem resume {out : Bytes} {next : Session} (ok : s.ring.Holds p.window h)
    (got : send p s e ts = .ok (out,next)) :
    next.ring.Holds p.window (h++out) ∧ out.length ≤ s.left ∧ next.left = s.left-out.length := by
  rw [send] at got
  cases hit : run e p ⟨s.ring,#[]⟩ s.left ts with
  | error => simp [hit] at got
  | ok val =>
    obtain ⟨t,k⟩ := val
    rw [hit] at got
    obtain ⟨a,_,le,rfl,rfl⟩ := (run_iff (ready ok)).mp hit
    cases got
    rw [out_append];simp only [List.nil_append]
    have ring := ok.commit ((Tape.mk s.ring #[]).append a).out
    rw [out_append] at ring
    simp only [List.nil_append] at ring
    exact ⟨ring,le,trivial⟩

theorem packets (ok : s.ring.Holds p.window h) (chunks : List (Engine × List Token)) :
    observe (transmit p s chunks) =
      feed p (LZ.start p h s.left) (chunks.flatMap Prod.snd) := by
  induction chunks generalizing s h with
  | nil => simp [observe,transmit,feed,LZ.start,ok.retained]
  | cons pckt more ih =>
    obtain ⟨e,ts⟩ := pckt
    rw [List.flatMap_cons,feed_append,← simulate ok,transmit]
    cases hit : send p s e ts with
    | error => rfl
    | ok res =>
      obtain ⟨out,next⟩ := res
      have saved := (resume ok hit).1
      have after := ih saved
      simp only [observe,chain,saved.retained]
      unfold LZ.start at after
      rw [← after]
      cases transmit p next more with
      | error => rfl
      | ok z => cases z;rfl

end RCompress.LZ.Tape

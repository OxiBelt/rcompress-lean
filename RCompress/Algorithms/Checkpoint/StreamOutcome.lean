import RCompress.Algorithms.Checkpoint.ResidualCut

namespace RCompress.LZ.Checkpoint
open Credit

def restrict (r : Nat) : Except Fault (Bytes × State) → Except Fault (Bytes × State)
  | .error f => .error f
  | .ok (x,last) => .ok (x,⟨retain r last.history,last.left⟩)

def stream (p : Limits) (r : Nat) (h : Bytes) (k : Nat) (ts : List Token) :=
  restrict r (feed p (start p h k) ts)

variable {p : Limits} {h g x : Bytes} {ts : List Token} {r k : Nat}

theorem emitted (ok : Expands p h ts x) (cap : r ≤ p.window) (room : x.length ≤ k) :
    stream p r h k ts = .ok (x,⟨retain r (h++x),k-x.length⟩) := by
  rw [stream,feed_iff.mpr ⟨ok,room,rfl⟩,restrict,start]
  dsimp only
  rw [shrink cap]

theorem streamIff (ok : Expands p h ts x) (cap : r ≤ p.window) (room : x.length ≤ k) :
    stream p r h k ts = stream p r g k ts ↔ observe p r h ts = observe p r g ts := by
  rw [emitted ok cap room,outcome ok,residual,count ok,← cancel h g x r]
  constructor
  · intro eq
    unfold stream at eq
    cases run : feed p (start p g k) ts with
    | error => simp [run,restrict] at eq
    | ok z =>
      obtain ⟨y,last⟩ := z
      obtain ⟨valid,credit,rfl⟩ := feed_iff.mp run
      rw [run,restrict,start] at eq
      dsimp only at eq
      rw [shrink cap] at eq
      simp only [Except.ok.injEq,Prod.mk.injEq,State.mk.injEq] at eq
      obtain ⟨rfl,suffix,_⟩ := eq
      exact ⟨valid,suffix⟩
  · rintro ⟨valid,e⟩
    rw [e,emitted valid cap room]

end RCompress.LZ.Checkpoint
